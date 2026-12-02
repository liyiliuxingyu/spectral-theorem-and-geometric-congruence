#!/usr/bin/env python3
"""显式取回或离线读取固定 Fandol 0.3 归档；默认仅显示说明。"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import urllib.request

sys.dont_write_bytecode = True
from check_fandol import ARCHIVE_SHA256, ARCHIVE_URL, FONT_PREFIX, FONTS


ARCHIVES = {
    "fandol.tar.xz": (ARCHIVE_URL, 21582588, ARCHIVE_SHA256),
    "fandol.doc.tar.xz": (
        ARCHIVE_URL.replace("fandol.tar.xz", "fandol.doc.tar.xz"),
        12168,
        "bc612f810ba56397700b678adecd43613f35a6fce9f4204c3357b874709843d0",
    ),
}
DOCUMENTS = {
    "README": (645, "32537e063f4c7d4aebf016d5c8279cbce13f34fc8970f24b2578a3c04d0f8ca6"),
    "COPYING": (35737, "853b586f0d520493390e571431afaf36a5fbb27dcfd239338a7ee9b0505cb004"),
}
DEFAULT_DESTINATION = (
    Path.home() / ".cache" / "spectral-theorem-and-geometric-congruence" / "fandol-0.3"
)


def checked_bytes(path, size, digest):
    if path.stat().st_size != size:
        raise ValueError("文件长度不符：" + str(path))
    content = path.read_bytes()
    if hashlib.sha256(content).hexdigest() != digest:
        raise ValueError("SHA-256 不符：" + str(path))
    return content


def obtain_archive(name, output, archive_dir):
    url, size, digest = ARCHIVES[name]
    if archive_dir is not None:
        # 本地模式没有网络调用；先完整校验，再复制。
        content = checked_bytes(archive_dir / name, size, digest)
        output.write_bytes(content)
    else:
        print("下载：" + url)
        request = urllib.request.Request(url, headers={"User-Agent": "FandolPinnedFetcher/1"})
        with urllib.request.urlopen(request, timeout=60) as response, output.open("wb") as target:
            if not response.geturl().startswith("https://"):
                raise ValueError("拒绝非 HTTPS 下载结果。")
            count = 0
            while True:
                block = response.read(1024 * 1024)
                if not block:
                    break
                count += len(block)
                if count > size:
                    raise ValueError("下载文件超出固定版本长度：" + name)
                target.write(block)
    checked_bytes(output, size, digest)
    print("通过：{}，SHA-256={}".format(name, digest))


def extract_selected(archive_path, prefix, selected, output_dir):
    output_dir.mkdir()
    with tarfile.open(archive_path, mode="r:xz") as archive:
        members = archive.getmembers()
        for name, (size, digest) in selected.items():
            matches = [member for member in members if member.name == prefix + name]
            if len(matches) != 1 or not matches[0].isfile() or matches[0].size != size:
                raise ValueError("缺少唯一的预期普通文件：" + prefix + name)
            with archive.extractfile(matches[0]) as source:
                content = source.read(size + 1)
            if len(content) != size or hashlib.sha256(content).hexdigest() != digest:
                raise ValueError("包内文件校验失败：" + prefix + name)
            # 不使用 extract/extractall，不接受包内路径、链接或文件权限。
            (output_dir / name).write_bytes(content)
            print("通过：" + name)


def prepare(destination, archive_dir):
    if destination.exists() or destination.is_symlink():
        raise ValueError("目标已存在；请指定一个尚不存在的 --destination：" + str(destination))
    destination.parent.mkdir(parents=True, exist_ok=True)
    # 所有下载、包内校验完成前，只写临时目录；失败不留下交付目录。
    with tempfile.TemporaryDirectory(prefix=".fandol-staging-", dir=destination.parent) as temporary:
        stage = Path(temporary)
        archives = stage / "archives"
        archives.mkdir()
        for name in ARCHIVES:
            obtain_archive(name, archives / name, archive_dir)
        extract_selected(archives / "fandol.tar.xz", FONT_PREFIX, FONTS, stage / "otf")
        extract_selected(
            archives / "fandol.doc.tar.xz", "doc/fonts/fandol/", DOCUMENTS, stage / "upstream"
        )
        record = {
            "version": "Fandol 0.3 (2015-07-18), TeX Live 2025 tlnet-final",
            "archives": {
                name: {"url": url, "bytes": size, "sha256": digest}
                for name, (url, size, digest) in ARCHIVES.items()
            },
            "fonts": {name: {"bytes": size, "sha256": digest} for name, (size, digest) in FONTS.items()},
            "source_status": "Verified archives contain OTF and licensing documents; preferred editing source not verified.",
            "installation": "No system fonts, TeX configuration, or document settings have been changed.",
        }
        (stage / "MANIFEST.json").write_text(
            json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )
        # 同一文件系统改名；拒绝覆盖另一进程新建的非空目标。
        if destination.exists() or destination.is_symlink():
            raise ValueError("目标在处理期间已出现，停止：" + str(destination))
        os.rename(stage, destination)
    print("完成：" + str(destination))
    print("已保留两个原始归档、三个 OTF、原始 README/COPYING 和清单；未安装字体。")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--download", action="store_true", help="明确允许从固定 HTTPS 地址下载两个归档")
    mode.add_argument("--archive-dir", type=Path, help="只读本地目录中的两个固定归档；不联网")
    parser.add_argument("--destination", type=Path, default=DEFAULT_DESTINATION, help="尚不存在的输出目录")
    args = parser.parse_args()
    if not args.download and args.archive_dir is None:
        print("默认不联网、不写文件。请在工程根目录显式选择：")
        print("  python3 fonts/fetch_fandol.py --download")
        print("或离线读取两个已取得的归档：")
        print("  python3 fonts/fetch_fandol.py --archive-dir /path/to/archives")
        print("默认输出目录：" + str(DEFAULT_DESTINATION))
        print("脚本只准备文件，不安装字体或更改 ctexbook 配置。详见 fonts/README.md。")
        return 0
    try:
        prepare(args.destination.expanduser().absolute(), args.archive_dir)
    except (OSError, ValueError, tarfile.TarError) as error:
        print("准备失败：" + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
