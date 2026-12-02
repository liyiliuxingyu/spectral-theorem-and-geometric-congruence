# 复验讲义中的 Lean 证明

使用 Lean 4.19.0、Lake 和与本目录锁文件匹配的 Mathlib。从工程根目录进入 `lean/` 后运行：

```sh
lean --version
lake exe cache get Mathlib.Algebra.Algebra.Spectrum.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Analysis.Calculus.Deriv.Add Mathlib.Analysis.Calculus.Deriv.Mul Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.Calculus.Deriv.Prod Mathlib.Analysis.Complex.CauchyIntegral Mathlib.Analysis.Complex.Conformal Mathlib.Analysis.Complex.RealDeriv Mathlib.Analysis.InnerProductSpace.Adjoint Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Analysis.InnerProductSpace.Projection Mathlib.Analysis.InnerProductSpace.l2Space Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Analysis.Normed.Operator.Compact Mathlib.Analysis.SpecialFunctions.Complex.Arg Mathlib.Analysis.SpecialFunctions.Exponential Mathlib.Analysis.SpecialFunctions.Integrals Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv Mathlib.Analysis.SpecificLimits.Basic Mathlib.Data.Matrix.Notation Mathlib.Data.Real.Basic Mathlib.Data.Real.Sqrt Mathlib.LinearAlgebra.Eigenspace.Basic Mathlib.LinearAlgebra.Matrix.Charpoly.Basic Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.LinearAlgebra.Matrix.Spectrum Mathlib.MeasureTheory.Function.L2Space Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.Module Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.Order.LocalExtr
python3 check.py
```

首次使用需安装 Elan 或同版本 Lean 与 Lake，并能取得锁定仓库及 Mathlib 编译缓存。不要用 `lake update` 随意刷新依赖。已准备好配套依赖时，可直接运行最后一条命令。若已有本地编译器及完整、同版本的模块目录，也可执行：

```sh
LEAN_PATH=/path/to/matching/objects python3 check.py --lean /path/to/lean
```

脚本从本包的源文件重新产生临时 `.olean`，不会用旧版本的同名本地证明替代源码；检查结束后删除这些临时文件。运行中如遇 Lean 出错、警告、缺失目标、意外公理或 `sorryAx`，脚本返回非零。当前检查目标的名称固定在 [check.py](check.py) 中。只核验整数矩阵证书可运行 `python3 check.py --certificate-only`（不需要 Mathlib）。只核验下面的有限和推导可运行 `python3 check.py --coordinates-only`（需要 Mathlib，但该文件不导入矩阵谱定理）。

| 对照讲义 | 源文件及其职责 |
|---|---|
| 导读例 0.1 | [整数矩阵证书](MatrixCertificate.lean)核对三个矩阵恒等式；[椭圆全等](EllipseCongruence.lean)核对真实欧氏保距双射、长短轴端点的极值刻画、坐标像及两条轴的长度。 |
| 导读例 0.1 的转角 | [具体旋转角](RotationAngle.lean)核对第一象限主值 $\arctan(1/2)$ 的正弦、余弦，以及对任意点的旋转公式。 |
| 定理 2.1：特征基从哪里来 | [谱定理的实矩阵表述](SpectralTheorem.lean)从 Mathlib 的 Hermitian 矩阵谱定理得到实标准正交特征基、两个正交恒等式及对角分解。 |
| 定理 2.1：为什么是全等 | [从谱定理到等距同构](SpectralCongruence.lean)使用真实的欧氏空间 `EuclideanSpace ℝ n` 和等距同构 `≃ᵢ`。它把新坐标下的点送回原坐标，并对所有实数水平给出对应。 |
| 已知一个正交矩阵时的推导 | [有限和版本](OrthogonalCoordinates.lean)逐项证明转置是双侧逆、内积与欧氏距离不变。假设行和列标准正交，并给出 $AQ=QD$ 或 $Q^TAQ=D$；这一文件本身不证明这样的 $Q$ 存在。 |
| 例 2.1：椭圆 | [从系数到点对](Example21.lean)独立计算两个实特征值、归一化特征方向、正交矩阵和标准形，并核验指定两点及其像的距离。 |
| 例 2.2：双曲线 | [负特征值的实例](Example22.lean)核验 $4xy=2u^2-2v^2$ 的换元、全部等值集保距双射、顶点的极小性质与坐标以及渐近线。此文件复用导读的平面欧氏距离定义。 |
| 例 2.3：旋转椭球 | [特征平面与三个半轴](Example23.lean)核验特征空间、标准正交基、正反换元、截面与半轴长度。 |
| 例 2.4：谱投影 | [从矩阵到正交分量](Example24.lean)核验两个投影的关系、向量分解以及两次作用的结果。 |
| 例 2.5：正定单位椭圆的全等判据 | [从单位曲线恢复系数](Example25.lean)、[消去平移](EllipseCenter.lean)、[从同谱构造等距](EllipseForward.lean)、[双向判据与全平面保距双射](EllipseClassification.lean)。 |
| 例 2.5 的三点定位补充 | [三个标志点](ChordLandmarks.lean)证明：到三个不共线点的弦长唯一确定一点；保距映射在三个这样的像点吻合，则在整个定义域吻合。 |
| 例 2.6：同谱不相似 | [原矩阵及特征空间](Example26Algebra.lean)。 |
| 例 2.6：两个几何证明 | [对称部分、主轴与分类反证](Example26Geometry.lean)；[最大弦长平方与非等距](Example26.lean)。 |
| 例 3.1：两次反射的次序 | [任意角的矩阵乘积、保距及具体点像](Example31.lean)。 |
| 例 3.2：四个转动 | [轨道、稳定子与区分两个点集的见证](Example32.lean)。 |
| 例 3.3：四个正交矩阵 | [互异特征轴各自反向](Example33.lean)，计算所有解及行列式。 |
| 例 3.4：允许混合哪些方向 | [三维稳定子的双向分类](Example34.lean)，区分一维和二维特征空间。 |
| 例 3.5：合同但不全等 | [分支间的最短距离与换元](HyperbolaGap.lean)；[四点距离排除保距映射](Example35.lean)。 |
| 例 3.6：斜反射 | [二元群、平均内积及可逆坐标变换](Example36.lean)。 |
| 导读例 0.2 | [伸缩、弦长与刚体运动](Example02.lean)。 |
| 例 4.1 | [无限序列上的旋转](HeadRotation.lean)与[伴随共轭及等值集等距](Example41.lean)。 |
| 例 4.2 | [一般正交投影](ProjectionGeometry.lean)、[具体的三角积分](Example42.lean)、[归一化测度和 L² 等价类](FourierL2.lean)、[实际投影、误差和唯一性](FourierBridge.lean)。 |
| 数学分析例 1.1 | [Example11](Example11.lean)：在单位圆上证明二次型的最值为 6 和 1，给出所有取等方向。 |
| 数学分析例 1.2 | [Example12](Example12.lean)：将沿任意方向的导数写成乘子条件；分类三个候选值，并用平方和独立证明全局上下界、取等条件和达到性。 |
| 数学分析例 1.3 | [Example13](Example13.lean)：验证含三次项的函数在具体穿孔邻域内严格大于原点值，说明余项为何不能改变极小性。 |
| 数学分析例 1.4 | [Example14](Example14.lean)：三个函数具有相同的退化 Hessian；分别证明严格极小、任意小邻域都有正负函数值、以及非严格极小。 |
| 数学分析例 1.5 | [Example15](Example15.lean)：从椭圆与它的旋转像的实际参数导数得到相同的欧氏速度；对每个定向参数区间积分，得到四分之一弧和整个周长均相等。 |
| 数学分析例 1.6 | [Example16](Example16.lean)：从实际一、二阶导数推导曲率；在两轴端点依次取值 $1/\sqrt6$、$6$，旋转后相应点的曲率大小不变。 |
| 例 4.3 | [Diag43](Diag43.lean)、[Compact43](Compact43.lean)、[Spectrum43](Spectrum43.lean)。 |
| 例 4.4 | [RankTwo44](RankTwo44.lean)、[Compact44](Compact44.lean)、[Kernel44](Kernel44.lean)、[Example44](Example44.lean)。 |
| 例 4.5 | [Diag43](Diag43.lean)、[Example45](Example45.lean)。 |
| 例 4.6 | [Diag43](Diag43.lean)、[Compact43](Compact43.lean)、[Quadratic46](Quadratic46.lean)、[Example46](Example46.lean)。 |
| 例 5.2 | [Example52](Example52.lean)。 |
| 例 6.1 | [Example61](Example61.lean)。 |
| 例 6.2 | [Example62](Example62.lean)。 |
| 例 6.3 | [Example63](Example63.lean)。 |
| 例 6.5 | [Example65](Example65.lean)。 |

单题检查示例：`python3 check.py --module Example35`。

只复验例 2.5 的双向判据及其本地依赖，可进入本目录执行 `python3 check.py --module EllipseClassification`。三点定位补充可用 `python3 check.py --module ChordLandmarks` 单查。省略 `--module` 会运行全部模块。

精确到目标的通过范围与未验证项见[接续状态](../接续状态.md)。Mathlib 定理的应用不是对讲义所用「球面取最大值、按维数归纳」证明的逐行翻译。
