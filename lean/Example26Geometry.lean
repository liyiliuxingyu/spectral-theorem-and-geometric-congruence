import EllipseClassification
import Example26Algebra

/-!
# 例 2.6：同谱的非对称矩阵不保证等值曲线全等

任意实二阶矩阵的二次型只由对称部分决定。对 I 与 J=[[1,1],[0,1]]，
相关对称部分分别是 I 与 [[1,1/2],[1/2,1]]，不是原来的 J。
两者正定，但真实特征多项式不同。因此圆与 x²+xy+y²=1 的椭圆，
即使允许旋转、反射和平移，也不全等。

最后给出该椭圆的正交主轴坐标、主轴截点和实数半轴长度。
-/

namespace SpectralExample.Example26Geometry

open scoped Matrix
open SpectralExample.Example25
open SpectralExample.EllipseClassification

noncomputable section

/-- 实坐标中的 pᵀMp，允许 M 非对称。 -/
def matrixQuadratic (M : Mat2) (p : Point) : ℝ :=
  p.1 * (applyMatrix M p).1 + p.2 * (applyMatrix M p).2

/-- (M+Mᵀ)/2 的三个独立系数。 -/
def symmetricPart (M : Mat2) : Sym2 :=
  ⟨M.a, (M.b + M.c) / 2, M.d⟩

/-- 对任意实二阶矩阵，反对称部分对二次型的贡献为零。 -/
theorem matrixQuadratic_eq_symmetricPart (M : Mat2) (p : Point) :
    matrixQuadratic M p = qForm (symmetricPart M) p := by
  simp only [matrixQuadratic, applyMatrix, symmetricPart, qForm]
  ring

/-- 坐标二次型确实是通常实矩阵乘法中的 pᵀMp。 -/
theorem matrixQuadratic_eq_dotProduct (M : Mat2) (p : Point) :
    matrixQuadratic M p =
      dotProduct (![p.1, p.2] : Fin 2 → ℝ)
        ((matMatrix M).mulVec ![p.1, p.2]) := by
  simp [matrixQuadratic, applyMatrix, matMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- 对称部分也与真实矩阵的 (M+Mᵀ)/2 完全一致。 -/
theorem symMatrix_symmetricPart (M : Mat2) :
    symMatrix (symmetricPart M) =
      (1 / 2 : ℝ) • (matMatrix M + (matMatrix M).transpose) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change M.a = (1 / 2 : ℝ) * (M.a + M.a)
    ring
  · change (M.b + M.c) / 2 = (1 / 2 : ℝ) * (M.b + M.c)
    ring
  · change (M.b + M.c) / 2 = (1 / 2 : ℝ) * (M.c + M.b)
    ring
  · change M.d = (1 / 2 : ℝ) * (M.d + M.d)
    ring

def identityMatrix : Mat2 := ⟨1, 0, 0, 1⟩
def jordanMatrix : Mat2 := ⟨1, 1, 0, 1⟩
def circleForm : Sym2 := ⟨1, 0, 1⟩
def jordanForm : Sym2 := ⟨1, 1 / 2, 1⟩

/-- 与代数文件使用同一个真实单位矩阵。 -/
theorem identityMatrix_eq_C :
    matMatrix identityMatrix = Example26Algebra.C := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMatrix, identityMatrix, Example26Algebra.C]

/-- 与代数文件使用同一个真实 Jordan 矩阵。 -/
theorem jordanMatrix_eq_J :
    matMatrix jordanMatrix = Example26Algebra.J := by
  rfl

theorem symmetricPart_identity : symmetricPart identityMatrix = circleForm := by
  norm_num [symmetricPart, identityMatrix, circleForm]

theorem symmetricPart_jordan : symmetricPart jordanMatrix = jordanForm := by
  norm_num [symmetricPart, jordanMatrix, jordanForm]

theorem circle_qForm (p : Point) : qForm circleForm p = p.1 ^ 2 + p.2 ^ 2 := by
  simp [qForm, circleForm]

theorem jordan_qForm (p : Point) :
    qForm jordanForm p = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
  norm_num [qForm, jordanForm]

theorem identity_quadratic (p : Point) :
    matrixQuadratic identityMatrix p = p.1 ^ 2 + p.2 ^ 2 := by
  rw [matrixQuadratic_eq_symmetricPart, symmetricPart_identity, circle_qForm]

theorem jordan_quadratic (p : Point) :
    matrixQuadratic jordanMatrix p = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
  rw [matrixQuadratic_eq_symmetricPart, symmetricPart_jordan, jordan_qForm]

private theorem sum_sq_pos (p : Point) (hp : p ≠ (0, 0)) :
    0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := by
      intro hy
      exact hp (Prod.ext hx hy)
    simpa [hx] using sq_pos_of_ne_zero hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg p.2)

theorem circle_positiveDefinite : PositiveDefinite circleForm := by
  intro p hp
  rw [circle_qForm]
  exact sum_sq_pos p hp

/-- x²+xy+y² = (x²+y²)/2 + (x+y)²/2 > 0（非零点）。 -/
theorem jordan_positiveDefinite : PositiveDefinite jordanForm := by
  intro p hp
  rw [jordan_qForm]
  have hs := sum_sq_pos p hp
  nlinarith only [hs, sq_nonneg (p.1 + p.2)]

theorem circle_charpoly :
    (symMatrix circleForm).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C 1 := by
  rw [symMatrix_charpoly]
  norm_num [trace, determinant, circleForm]

theorem jordan_symmetricPart_charpoly :
    (symMatrix jordanForm).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) * Polynomial.X +
        Polynomial.C (3 / 4 : ℝ) := by
  rw [symMatrix_charpoly]
  norm_num [trace, determinant, jordanForm]

/-- 真正决定几何的两个对称矩阵不同谱。 -/
theorem symmetricPart_charpoly_ne :
    (symMatrix circleForm).charpoly ≠ (symMatrix jordanForm).charpoly := by
  intro h
  have he := congrArg (Polynomial.eval (0 : ℝ)) h
  rw [circle_charpoly, jordan_symmetricPart_charpoly] at he
  norm_num at he

/-- 允许旋转、反射和平移，圆仍不能全等于这条椭圆。 -/
theorem circle_not_rigidCongruent_jordan :
    ¬ RigidCongruent circleForm jordanForm := by
  intro h
  exact symmetricPart_charpoly_ne
    ((rigidCongruent_iff_sameSpectrum circleForm jordanForm
      circle_positiveDefinite jordan_positiveDefinite).mp h)

/-- 用原始 I、J 的二次型表达同一个全平面刚体运动反例。 -/
theorem no_orthogonal_affine_unit_level_correspondence :
    ¬ ∃ (Q : Mat2) (b : Point), Orthogonal Q ∧
      ∀ p : Point, matrixQuadratic identityMatrix p = 1 ↔
        matrixQuadratic jordanMatrix (move Q b p) = 1 := by
  intro h
  apply circle_not_rigidCongruent_jordan
  rcases h with ⟨Q, b, hQ, hmap⟩
  refine ⟨Q, b, hQ, ?_⟩
  intro p
  simpa only [matrixQuadratic_eq_symmetricPart, symmetricPart_identity,
    symmetricPart_jordan] using hmap p

/-- 同一个真实矩阵反例同时具备同谱和不全等两个性质。 -/
theorem same_charpoly_but_no_rigid_congruence :
    (matMatrix identityMatrix).charpoly = (matMatrix jordanMatrix).charpoly ∧
      ¬ RigidCongruent circleForm jordanForm := by
  constructor
  · rw [identityMatrix_eq_C, jordanMatrix_eq_J]
    exact Example26Algebra.same_characteristic_polynomial
  · exact circle_not_rigidCongruent_jordan

/-- 主轴单位方向为 (r,-r) 与 (r,r)，r=√(1/2)。 -/
def diagonalUnit : ℝ := Real.sqrt (1 / 2 : ℝ)
def principalFrame : Mat2 := ⟨diagonalUnit, diagonalUnit, -diagonalUnit, diagonalUnit⟩

private theorem diagonalUnit_sq : diagonalUnit ^ 2 = (1 / 2 : ℝ) := by
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem principalFrame_orthogonal : Orthogonal principalFrame := by
  have hr := diagonalUnit_sq
  dsimp [Orthogonal, principalFrame]
  constructor
  · nlinarith only [hr]
  constructor
  · nlinarith only [hr]
  constructor
  · ring
  constructor
  · nlinarith only [hr]
  constructor
  · nlinarith only [hr]
  · ring

/-- 两条对角线方向确实分别是特征值 1/2、3/2 的特征方向。 -/
theorem principal_axis_eigenvectors :
    (symMatrix jordanForm).mulVec ![diagonalUnit, -diagonalUnit] =
      (1 / 2 : ℝ) • (![diagonalUnit, -diagonalUnit] : Fin 2 → ℝ) ∧
    (symMatrix jordanForm).mulVec ![diagonalUnit, diagonalUnit] =
      (3 / 2 : ℝ) • (![diagonalUnit, diagonalUnit] : Fin 2 → ℝ) := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symMatrix, jordanForm] <;> ring

/-- 主轴变换后系数是 1/2 和 3/2，因此两条半轴不同。 -/
theorem principal_normal_form (p : Point) :
    qForm jordanForm (applyMatrix principalFrame p) =
      (1 / 2 : ℝ) * p.1 ^ 2 + (3 / 2 : ℝ) * p.2 ^ 2 := by
  calc
    _ = diagonalUnit ^ 2 * p.1 ^ 2 + 3 * diagonalUnit ^ 2 * p.2 ^ 2 := by
      simp only [qForm, jordanForm, applyMatrix, principalFrame]
      ring
    _ = _ := by rw [diagonalUnit_sq]; ring

def majorRadius : ℝ := Real.sqrt 2
def minorRadius : ℝ := Real.sqrt (2 / 3 : ℝ)

theorem radii_positive : 0 < majorRadius ∧ 0 < minorRadius := by
  constructor <;> apply Real.sqrt_pos.mpr <;> norm_num

/-- 与第一主轴的交点恰好在参数 ±√2 处。 -/
theorem major_axis_intercepts (s : ℝ) :
    qForm jordanForm (applyMatrix principalFrame (s, 0)) = 1 ↔
      s = majorRadius ∨ s = -majorRadius := by
  have hr : majorRadius ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [principal_normal_form]
  constructor
  · intro h
    have hf : (s - majorRadius) * (s + majorRadius) = 0 := by
      nlinarith only [h, hr]
    rcases mul_eq_zero.mp hf with h₁ | h₂
    · exact Or.inl (by linarith only [h₁])
    · exact Or.inr (by linarith only [h₂])
  · rintro (h | h) <;> rw [h] <;> nlinarith only [hr]

/-- 与第二主轴的交点恰好在参数 ±√(2/3) 处。 -/
theorem minor_axis_intercepts (s : ℝ) :
    qForm jordanForm (applyMatrix principalFrame (0, s)) = 1 ↔
      s = minorRadius ∨ s = -minorRadius := by
  have hr : minorRadius ^ 2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [principal_normal_form]
  constructor
  · intro h
    have hf : (s - minorRadius) * (s + minorRadius) = 0 := by
      nlinarith only [h, hr]
    rcases mul_eq_zero.mp hf with h₁ | h₂
    · exact Or.inl (by linarith only [h₁])
    · exact Or.inr (by linarith only [h₂])
  · rintro (h | h) <;> rw [h] <;> nlinarith only [hr]

/-- 主轴截点到原点的真实欧氏距离，确认参数就是几何半轴长度。 -/
theorem principal_endpoint_distances :
    euclideanDistance (applyMatrix principalFrame (majorRadius, 0)) (0, 0) =
      majorRadius ∧
    euclideanDistance (applyMatrix principalFrame (0, minorRadius)) (0, 0) =
      minorRadius := by
  have hzero : applyMatrix principalFrame (0, 0) = (0, 0) := by
    simp [applyMatrix]
  constructor
  · rw [← hzero, orthogonal_preserves_distance principalFrame principalFrame_orthogonal]
    simpa only [euclideanDistance, distanceSquared, sub_zero, pow_two, zero_mul,
      add_zero] using Real.sqrt_sq (le_of_lt radii_positive.1)
  · rw [← hzero, orthogonal_preserves_distance principalFrame principalFrame_orthogonal]
    simpa only [euclideanDistance, distanceSquared, sub_zero, pow_two, zero_mul,
      zero_add] using Real.sqrt_sq (le_of_lt radii_positive.2)

end
end SpectralExample.Example26Geometry

#print axioms SpectralExample.Example26Geometry.matrixQuadratic_eq_symmetricPart
#print axioms SpectralExample.Example26Geometry.matrixQuadratic_eq_dotProduct
#print axioms SpectralExample.Example26Geometry.symMatrix_symmetricPart
#print axioms SpectralExample.Example26Geometry.identityMatrix_eq_C
#print axioms SpectralExample.Example26Geometry.jordanMatrix_eq_J
#print axioms SpectralExample.Example26Geometry.circle_positiveDefinite
#print axioms SpectralExample.Example26Geometry.jordan_positiveDefinite
#print axioms SpectralExample.Example26Geometry.circle_charpoly
#print axioms SpectralExample.Example26Geometry.jordan_symmetricPart_charpoly
#print axioms SpectralExample.Example26Geometry.symmetricPart_charpoly_ne
#print axioms SpectralExample.Example26Geometry.circle_not_rigidCongruent_jordan
#print axioms SpectralExample.Example26Geometry.no_orthogonal_affine_unit_level_correspondence
#print axioms SpectralExample.Example26Geometry.same_charpoly_but_no_rigid_congruence
#print axioms SpectralExample.Example26Geometry.principalFrame_orthogonal
#print axioms SpectralExample.Example26Geometry.principal_axis_eigenvectors
#print axioms SpectralExample.Example26Geometry.principal_normal_form
#print axioms SpectralExample.Example26Geometry.major_axis_intercepts
#print axioms SpectralExample.Example26Geometry.minor_axis_intercepts
#print axioms SpectralExample.Example26Geometry.principal_endpoint_distances
