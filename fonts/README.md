# Fandol 字体核验

本目录提供校验脚本、可选的固定版本取回脚本和来源记录，**没有分发原始字库**。讲义 PDF 已嵌入阅读所需的字体子集；重新编译仍需在本机准备完整的 TeX 字体环境。

## 固定来源

本版使用 Fandol **0.3（2015-07-18）** 的原始 OTF。已实际取得并检查下列 TeX Live 2025 历史发行包：

- [字体运行时包 fandol.tar.xz](https://ftp.math.utah.edu/pub/tex/historic/systems/texlive/2025/tlnet-final/archive/fandol.tar.xz)
  - SHA-256：`0b71eebb1c9b9fbd1eb4281f8af3f6c1a556a394ba2b6eae69ed9bb76c5fa56a`
- [原始 README 与 COPYING：fandol.doc.tar.xz](https://ftp.math.utah.edu/pub/tex/historic/systems/texlive/2025/tlnet-final/archive/fandol.doc.tar.xz)
  - SHA-256：`bc612f810ba56397700b678adecd43613f35a6fce9f4204c3357b874709843d0`

字体包内的 OTF 位于 `fonts/opentype/public/fandol/`；文档包内的原始说明和许可证位于 `doc/fonts/fandol/README`、`doc/fonts/fandol/COPYING`。上游说明声明采用 GPL 与字体嵌入例外。上述文件是发行用 OTF 和配套文档；本记录不将它们称为已取得首选字型编辑源的完整源码包。

## 原字库交付的核实范围

已逐项检查上述两个固定归档：运行时包只有八个 OTF 和 TeX Live 包记录；文档包只有原始 README、COPYING 和包记录。原始 README 记载使用 FontForge、Inkscape 编辑轮廓、AFDKO 编译 OTF，但这两份归档中没有相应的编辑文件或构建脚本；[CTAN 上游文件页](https://ctan.org/tex-archive/obsolete/fonts/fandol)也没有提供足以核实这些编辑源的文件。这里的结论限于已核实的归档与上游文件列表，不断言编辑源从未在其他地方发布。

[GPLv3 第 1、6 节](https://www.gnu.org/licenses/gpl-3.0.en.html)区分修改作品所首选的源形式与非源形式，并规定非源形式交付所对应的源码条件。随包的字体例外针对把字体嵌入文档的情形，不能据此确认独立再分发原 OTF 时的源码条件已经满足。因为尚未核实首选编辑源，本仓库没有把三个 OTF 连同发行说明重新打包公开。以下脚本让需要重编的读者从上游历史原址取得并核验原归档，保留原始许可证；不声称这些归档已经构成完整编辑源码交付。

## 可选取回及离线准备

在工程根目录运行下列命令，默认只显示操作提示，不联网、不创建输出目录：

```sh
python3 fonts/fetch_fandol.py

# 明确联网：从上列两个固定 HTTPS 地址下载并校验
python3 fonts/fetch_fandol.py --download

# 离线：目录中须已包含 fandol.tar.xz 和 fandol.doc.tar.xz
python3 fonts/fetch_fandol.py --archive-dir /path/to/archives
```

默认输出到用户目录下的 `.cache/spectral-theorem-and-geometric-congruence/fandol-0.3/`，不写入工程树；可以用 `--destination /path/to/new-directory` 指定一个尚不存在的目录。脚本先核对两个完整归档的长度和 SHA-256，再核对并提取三个指定 OTF 与原始 README/COPYING。它不使用归档自带的路径直接解压，也不接受符号链接；失败时不生成完成的输出目录。

输出含 `archives/`（两个未修改归档）、`otf/`（三个未修改 OTF）、`upstream/`（原始许可证与说明）和记录来源与散列的 `MANIFEST.json`。可在联网机器上完成此步骤，再把整个目录带到离线机器；已经有两个归档时使用 `--archive-dir` 即可全程离线核验。脚本不安装字体、不运行字体缓存、不修改 TeX 配置，字体安装仍由本机 TeX 环境管理。这只准备本版所需的三个中文原字体，不能代替完整的 TeX 离线环境；主文档的标准 `ctexbook` 默认排版保持不变。请勿把下载目录误加入本仓库。

## 使用方法

需要 Python 3.8 或更高版本，无第三方 Python 依赖。在工程根目录运行：

```sh
# 使用与 XeLaTeX 相同的 TeX 搜索环境，校验本机安装的字体
python3 fonts/check_fandol.py

# 校验已经下载的历史字体包；此模式不需要安装 TeX
python3 fonts/check_fandol.py --archive /path/to/fandol.tar.xz
```

Windows 可将 `python3` 换成 `py -3`。若命令不在 PATH 中，本机模式可指定 `--kpsewhich /path/to/kpsewhich`。

脚本不联网、不安装字体、不向磁盘提取包内文件。历史包模式先验证完整压缩包的 SHA-256，再通过 `tarfile` 读取三个指定普通文件并逐个核验；本机模式用 `kpsewhich` 定位这三个字体。任一文件缺失或不匹配均返回非零状态。`--archive` 只检查字体包，不检查另行提供的文档包。

这些检查覆盖本版 PDF 实际使用的三个中文原字体，不代表全部 TeX 依赖已安装，也不保证不同平台的默认字体选择和分页一致。主文档继续使用标准 `ctexbook` 默认配置。

## 三个原字体的 SHA-256

| 文件 | SHA-256 |
|---|---|
| `FandolSong-Regular.otf` | `a3820003227d4abe31fe28b493200d94a849ccfd078b50a019264f70353020b0` |
| `FandolSong-Bold.otf` | `ffa76a70e128947a4dd22151d5ee829b23e24ce3cb6fe8ad49891cd1c2d9e9b9` |
| `FandolKai-Regular.otf` | `ea7e7fb4f9b3ac694a68d43946e04d21deed6e8c29a7c2d3081e1a4138f2f827` |

以上散列属于未修改的完整 OTF，不是 PDF 内嵌字体子集的散列。
