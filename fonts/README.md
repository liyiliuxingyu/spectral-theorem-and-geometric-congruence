# Fandol 字体核验

本目录只提供校验脚本和来源记录，**没有分发原始字库**。讲义 PDF 已嵌入阅读所需的字体子集；重新编译仍需在本机准备完整的 TeX 字体环境。

## 固定来源

本版使用 Fandol **0.3（2015-07-18）** 的原始 OTF。已实际取得并检查下列 TeX Live 2025 历史发行包：

- [字体运行时包 fandol.tar.xz](https://ftp.math.utah.edu/pub/tex/historic/systems/texlive/2025/tlnet-final/archive/fandol.tar.xz)
  - SHA-256：`0b71eebb1c9b9fbd1eb4281f8af3f6c1a556a394ba2b6eae69ed9bb76c5fa56a`
- [原始 README 与 COPYING：fandol.doc.tar.xz](https://ftp.math.utah.edu/pub/tex/historic/systems/texlive/2025/tlnet-final/archive/fandol.doc.tar.xz)
  - SHA-256：`bc612f810ba56397700b678adecd43613f35a6fce9f4204c3357b874709843d0`

字体包内的 OTF 位于 `fonts/opentype/public/fandol/`；文档包内的原始说明和许可证位于 `doc/fonts/fandol/README`、`doc/fonts/fandol/COPYING`。上游说明声明采用 GPL 与字体嵌入例外。上述文件是发行用 OTF 和配套文档；本记录不将它们称为已取得首选字型编辑源的完整源码包。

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
