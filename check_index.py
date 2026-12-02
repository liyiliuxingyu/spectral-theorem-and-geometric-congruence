#!/usr/bin/env python3
"""Read-only TeX/Markdown/PDF example-index audit; see --help for dependencies."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import sys
import unicodedata
from urllib.parse import unquote, urlsplit

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
COMMAND = re.compile(r"\\([A-Za-z@]+|.)")
LINK = re.compile(r"(?<!!)\[([^\]\n]*)\]\(([^)\n]*)\)")
IDENT = re.compile(r"(?:[0-9]+|[A-Z]+)\.[1-9][0-9]*\Z")


class AuditError(Exception):
    pass


def compact(text):
    return re.sub(r"\s+", "", text)


def local(root, name):
    path = (root / name).resolve()
    try:
        path.relative_to(root)
    except ValueError:
        raise AuditError("路径位于工程之外：" + str(name))
    return path


def uncomment(text):
    return re.sub(r"(?<!\\)(?:\\\\)*%[^\n]*",
                  lambda match: " " * len(match.group()), text)


def group(text, index, where):
    while index < len(text) and text[index].isspace():
        index += 1
    if index == len(text) or text[index] != "{":
        raise AuditError(where + "：缺少花括号参数")
    start, depth = index + 1, 1
    index += 1
    while index < len(text):
        if text[index] == "\\":
            index += 2
            continue
        depth += (text[index] == "{") - (text[index] == "}")
        if depth == 0:
            return text[start:index], index + 1
        index += 1
    raise AuditError(where + "：花括号未闭合")


def letters(number):
    result = ""
    while number:
        number, digit = divmod(number - 1, 26)
        result = chr(65 + digit) + result
    return result


def source_examples(root, main):
    state = {"active": False, "done": False, "mode": "main", "chapter": 0, "number": 0}
    rows, stack, files = [], [], set()

    def walk(path):
        if path in stack:
            raise AuditError("TeX 循环引用：" + str(path))
        stack.append(path)
        files.add(path)
        text = uncomment(path.read_text(encoding="utf-8"))
        offset = 0
        while not state["done"]:
            match = COMMAND.search(text, offset)
            if not match:
                break
            command, offset = match.group(1), match.end()
            where = "{}:{}".format(path.relative_to(root), text.count("\n", 0, offset) + 1)
            if command in ("input", "include"):
                target, offset = group(text, offset, where)
                if "\\" in target or "#" in target:
                    raise AuditError(where + "：仅支持字面的输入路径")
                walk(local(root, target if Path(target).suffix else target + ".tex"))
            elif command in ("begin", "end"):
                env, offset = group(text, offset, where)
                if env == "document":
                    state["active"] = command == "begin"
                    state["done"] = command == "end"
                elif command == "begin" and env in ("verbatim", "lstlisting", "minted"):
                    marker = r"\end{" + env + "}"
                    end = text.find(marker, offset)
                    if end < 0:
                        raise AuditError(where + "：文字代码环境未闭合")
                    offset = end + len(marker)
                elif state["active"] and command == "begin" and env == "example":
                    title, offset = group(text, offset, where)
                    state["number"] += 1
                    chapter = (letters(state["chapter"]) if state["mode"] == "appendix"
                               else str(state["chapter"]))
                    rows.append({"id": chapter + "." + str(state["number"]),
                                 "title": title.strip(), "source": where})
            elif state["active"]:
                if command in ("frontmatter", "mainmatter", "backmatter", "appendix"):
                    state["mode"] = {"frontmatter": "front", "mainmatter": "main",
                                     "backmatter": "back", "appendix": "appendix"}[command]
                    if command == "appendix":
                        state["chapter"], state["number"] = 0, 0
                elif command == "chapter":
                    while offset < len(text) and text[offset].isspace():
                        offset += 1
                    starred = offset < len(text) and text[offset] == "*"
                    _, offset = group(text, offset + int(starred), where)
                    if not starred and state["mode"] in ("main", "appendix"):
                        state["chapter"] += 1
                        state["number"] = 0
        stack.pop()

    walk(main)
    ids = [row["id"] for row in rows]
    if not rows or len(set(ids)) != len(ids):
        raise AuditError("TeX 例题为空或有重复编号")
    return rows, files


def index_rows(path):
    text = path.read_text(encoding="utf-8")
    required = ["题号", "题名", "PDF页", "印刷页", "核验状态", "对应Lean源码"]
    positions, rows = None, []
    for number, line in enumerate(text.splitlines(), 1):
        if not line.strip().startswith("|"):
            continue
        cells = [cell.strip().replace(r"\|", "|") for cell in
                 re.split(r"(?<!\\)\|", line.strip().strip("|"))]
        keys = [compact(cell) for cell in cells]
        if all(key in keys for key in required):
            positions = {key: keys.index(key) for key in required}
            continue
        if not cells or not IDENT.fullmatch(cells[0]):
            continue
        if positions is None or len(cells) != len(required):
            raise AuditError("{}:{}：表头或列数不正确".format(path.name, number))
        row = {key: cells[index] for key, index in positions.items()}
        if not re.fullmatch(r"[1-9][0-9]*", row["PDF页"]):
            raise AuditError("{}：PDF 页不是正整数".format(row["题号"]))
        if not row["印刷页"] or not row["核验状态"]:
            raise AuditError("{}：页标签/状态为空".format(row["题号"]))
        rows.append({"id": row["题号"], "title": row["题名"],
                     "page": int(row["PDF页"]), "label": row["印刷页"],
                     "status": row["核验状态"], "lean": row["对应Lean源码"]})
    ids = [row["id"] for row in rows]
    if not rows or len(set(ids)) != len(ids):
        raise AuditError("Markdown 例题为空或有重复编号")
    return text, rows


def lean_links(root, index, text):
    result = []
    for label, href in LINK.findall(text):
        parsed = urlsplit(href.strip().strip("<>"))
        target = unquote(parsed.path)
        if not target.lower().endswith(".lean"):
            continue
        if parsed.scheme or parsed.netloc:
            raise AuditError("无法以本地文件校验外部 Lean 链接：" + href)
        path = local(root, index.parent.relative_to(root) / target)
        if not path.is_file():
            raise AuditError("Lean 链接不存在：{} ({})".format(href, label))
        result.append(path)
    return result


def pdf_text(text):
    return compact(unicodedata.normalize("NFKC", text))


def title_text(title):
    title = re.sub(r"\\(?:text|textbf|mathrm|mathbf|mathit|mathbb|emph|bm)\b", "", title)
    if re.search(r"\\[A-Za-z]+", title):
        raise AuditError("题名包含当前工具不支持的 TeX 命令：" + title)
    return title.replace("$", "").replace("{", "").replace("}", "").replace("~", " ")


def audit_pdf(path, markdown, source, rows, verbose):
    try:
        import fitz
        from pypdf import PdfReader
    except ImportError as error:
        raise AuditError("完整模式需 PyMuPDF 与 pypdf；运行 python -m pip install "
                         "PyMuPDF pypdf，或显式使用 --source-only。原错误：" + str(error))
    reader = PdfReader(str(path))
    expected = {"example." + row["id"] for row in source}
    targets = {key: value for key, value in reader.named_destinations.items()
               if key.startswith("example.")}
    if set(targets) != expected:
        raise AuditError("PDF 目标不匹配；缺少{}，多出{}".format(
            sorted(expected - set(targets)), sorted(set(targets) - expected)))
    labels = reader.page_labels
    if len(labels) != len(reader.pages):
        raise AuditError("PDF 页标签数与物理页数不一致")
    tick = chr(96)
    hashes = set(re.findall(r"SHA-256\s*[:：]\s*" + tick +
                           r"([0-9a-fA-F]{64})" + tick, markdown))
    if hashes and hashes != {hashlib.sha256(path.read_bytes()).hexdigest()}:
        raise AuditError("Markdown 登记的 PDF SHA-256 与实际文件不一致")
    total = re.search(r"页面核对依据[^\n]*共\s*([0-9]+)\s*页", markdown)
    if total and int(total.group(1)) != len(reader.pages):
        raise AuditError("Markdown 登记的 PDF 总页数不一致")
    with fitz.open(str(path)) as document:
        if len(document) != len(reader.pages):
            raise AuditError("两个 PDF 库读取的物理页数不同")
        for example, row in zip(source, rows):
            name = "example." + example["id"]
            dest = targets[name]
            index = reader.get_destination_page_number(dest)
            if not isinstance(index, int) or not 0 <= index < len(reader.pages):
                raise AuditError(name + " 的目标页无效")
            if row["page"] != index + 1 or row["label"] != labels[index]:
                raise AuditError("{}：索引页号/标签为{} / {}，实际题首页为{} / {}".format(
                    name, row["page"], row["label"], index + 1, labels[index]))
            try:
                top = float(dest.get("/Top"))
            except (TypeError, ValueError):
                raise AuditError(name + " 缺少可定位题首的 /Top 坐标")
            page = document[index]
            y = (fitz.Point(0, top) * page.transformation_matrix).y
            width, height = page.cropbox.width, page.cropbox.height
            if not -1 <= y <= height + 1:
                raise AuditError(name + " 的目标坐标位于页面之外")
            nearby = page.get_text(clip=fitz.Rect(0, max(0, y - 12), width, min(height, y + 60)))
            needle = pdf_text("例" + example["id"] + title_text(example["title"]))
            if needle not in pdf_text(nearby):
                raise AuditError("{}：目标附近题号/题名不匹配，附近文本={!r}".format(
                    name, compact(nearby)[:160]))
            if verbose:
                print("{}：PDF {}，标签 {}，{}".format(
                    example["id"], index + 1, labels[index], example["title"]))
    return len(reader.pages), len(targets)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="只读检查逐题索引与 TeX/PDF：题号、题名、题首页、页面标签及全部本地 Lean 链接。",
        epilog="依赖：源码模式只需 Python 3.8+ 标准库；完整 PDF 模式需 PyMuPDF 和 pypdf "
               "(python -m pip install PyMuPDF pypdf)。不写文件、不编译 LaTeX/Lean，"
               "不以链接存在代替证明通过。TeX 支持本工程使用的字面 input/include 与章节计数。")
    parser.add_argument("--root", type=Path, default=ROOT, help="工程根目录，默认本脚本目录")
    parser.add_argument("--tex", default="谱定理与全等.tex", help="主 TeX 相对路径")
    parser.add_argument("--index", default="题目核验索引.md", help="索引 Markdown 相对路径")
    parser.add_argument("--pdf", default="谱定理与全等_逐节例题加强版.pdf", help="PDF 相对路径")
    parser.add_argument("--source-only", action="store_true", help="显式跳过所有 PDF 检查")
    parser.add_argument("--expect-examples", type=int, help="可选的总题数约束；默认从 TeX 动态读取")
    parser.add_argument("--verbose", action="store_true", help="逐题打印 PDF 核对位置")
    args = parser.parse_args(argv)
    try:
        root = args.root.resolve()
        source, files = source_examples(root, local(root, args.tex))
        index = local(root, args.index)
        text, rows = index_rows(index)
        if [row["id"] for row in source] != [row["id"] for row in rows]:
            raise AuditError("源码与索引的例题编号、顺序或总数不同")
        if args.expect_examples is not None and len(rows) != args.expect_examples:
            raise AuditError("要求{}道例题，实际{}道".format(args.expect_examples, len(rows)))
        for example, row in zip(source, rows):
            if compact(example["title"]) != compact(row["title"]):
                raise AuditError("{}：题名与{}的源码不同".format(example["id"], example["source"]))
            if row["status"] == "已核验" and not any(
                    urlsplit(href.strip()).path.lower().endswith(".lean")
                    for _, href in LINK.findall(row["lean"])):
                raise AuditError(row["id"] + "：已核验行没有 Lean 链接")
        links = lean_links(root, index, text)
        print("源码/索引通过：{}道题、{}个TeX文件、{}个Lean链接（{}个不同文件）。".format(
            len(rows), len(files), len(links), len(set(links))))
        print("状态动态统计：" + "；".join("{} {}道".format(key, value)
              for key, value in Counter(row["status"] for row in rows).items()))
        if args.source_only:
            print("已显式跳过 PDF：未检查页号、页面标签与题首目标。")
        else:
            pages, targets = audit_pdf(local(root, args.pdf), text, source, rows, args.verbose)
            print("PDF通过：{}页、{}个命名目标；题首页、页面标签、题号和题名全部一致。".format(
                pages, targets))
        return 0
    except (AuditError, OSError, UnicodeError, ValueError) as error:
        print("核验失败：" + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
