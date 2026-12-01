#!/usr/bin/env python3
"""只读校验讲义使用的三个 Fandol 原始 OTF；不下载、安装或解压文件。"""

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile


ARCHIVE_URL = (
    "https://ftp.math.utah.edu/pub/tex/historic/systems/texlive/"
    "2025/tlnet-final/archive/fandol.tar.xz"
)
ARCHIVE_SHA256 = "0b71eebb1c9b9fbd1eb4281f8af3f6c1a556a394ba2b6eae69ed9bb76c5fa56a"
FONT_PREFIX = "fonts/opentype/public/fandol/"
FONTS = {
    "FandolSong-Regular.otf": (
        4947904,
        "a3820003227d4abe31fe28b493200d94a849ccfd078b50a019264f70353020b0",
    ),
    "FandolSong-Bold.otf": (
        5777588,
        "ffa76a70e128947a4dd22151d5ee829b23e24ce3cb6fe8ad49891cd1c2d9e9b9",
    ),
    "FandolKai-Regular.otf": (
        7790552,
        "ea7e7fb4f9b3ac694a68d43946e04d21deed6e8c29a7c2d3081e1a4138f2f827",
    ),
}


def digest_stream(stream):
    digest = hashlib.sha256()
    for block in iter(lambda: stream.read(1024 * 1024), b""):
        digest.update(block)
    return digest.hexdigest()


def check_font(name, size, stream):
    expected_size, expected_digest = FONTS[name]
    actual_digest = digest_stream(stream)
    if size != expected_size or actual_digest != expected_digest:
        raise ValueError(
            "{} 不匹配：实际 {} 字节，SHA-256={}；预期 {} 字节，SHA-256={}".format(
                name, size, actual_digest, expected_size, expected_digest
            )
        )
    print("通过：{}  SHA-256={}".format(name, actual_digest))


def check_archive(path):
    with path.open("rb") as stream:
        actual_digest = digest_stream(stream)
    if actual_digest != ARCHIVE_SHA256:
        raise ValueError(
            "压缩包 SHA-256 不匹配，停止读取包内字体。实际={}；预期={}".format(
                actual_digest, ARCHIVE_SHA256
            )
        )
    print("通过：历史压缩包 SHA-256={}".format(actual_digest))
    with tarfile.open(path, mode="r:xz") as archive:
        members = archive.getmembers()
        for name in FONTS:
            matches = [item for item in members if item.name == FONT_PREFIX + name]
            if len(matches) != 1 or not matches[0].isfile():
                raise ValueError("包内缺少唯一的普通字体文件：" + FONT_PREFIX + name)
            member = matches[0]
            with archive.extractfile(member) as stream:
                check_font(name, member.size, stream)


def check_installed(command):
    executable = shutil.which(command)
    if executable is None:
        raise ValueError("未找到 kpsewhich；请使用配套 TeX 环境，或改用 --archive。")
    for name in FONTS:
        result = subprocess.run(
            [executable, name],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
        )
        paths = [line.strip() for line in result.stdout.splitlines() if line.strip()]
        if result.returncode != 0 or len(paths) != 1:
            raise ValueError("kpsewhich 未能唯一定位 {}：{}".format(name, result.stderr.strip()))
        path = Path(paths[0])
        print("文件：" + str(path))
        with path.open("rb") as stream:
            check_font(name, path.stat().st_size, stream)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="校验已下载的固定历史 fandol.tar.xz")
    parser.add_argument("--kpsewhich", default="kpsewhich", help="本机校验使用的 kpsewhich 命令或路径")
    args = parser.parse_args()
    try:
        if args.archive is not None:
            check_archive(args.archive)
        else:
            check_installed(args.kpsewhich)
    except (OSError, ValueError, tarfile.TarError, subprocess.SubprocessError) as error:
        print("校验失败：" + str(error), file=sys.stderr)
        return 1
    print("通过：三个原始 OTF 均与本版讲义的字体记录一致。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
