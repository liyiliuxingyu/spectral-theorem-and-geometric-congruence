import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# 例 2.6 的代数部分：同特征多项式，却不相似

所有矩阵都是真实的 Mathlib 二阶实矩阵。
I₂ 与 Jordan 块 J 的特征多项式均为 (X-1)²。
然而任一具有左逆的 S 都不能给出 T I₂ S = J，
也不能满足 I₂ S = S J。这直接排除通常的可逆共轭相似。
最后逐向量刻画两个 λ=1 特征空间，不把根的重数误作特征空间维数。
-/

open scoped Matrix

namespace SpectralExample.Example26Algebra

noncomputable section

abbrev RealMatrix := Matrix (Fin 2) (Fin 2) ℝ
abbrev RealVector := Fin 2 → ℝ

def C : RealMatrix := 1
def J : RealMatrix := !![1, 1; 0, 1]

/-- 从 Mathlib 的 det(XI-C) 定义直接计算单位矩阵的真实特征多项式。 -/
theorem C_charpoly :
    C.charpoly = (Polynomial.X - (1 : Polynomial ℝ)) ^ 2 := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, C, pow_two]

/-- Jordan 块的代数特征值重数为2；并不因此拥有两个独立特征方向。 -/
theorem J_charpoly :
    J.charpoly = (Polynomial.X - (1 : Polynomial ℝ)) ^ 2 := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, J, pow_two]

theorem same_characteristic_polynomial : C.charpoly = J.charpoly :=
  C_charpoly.trans J_charpoly.symm

theorem J_ne_C : J ≠ C := by
  intro h
  have h01 := congrArg (fun M : RealMatrix => M 0 1) h
  norm_num [C, J] at h01

/-- 一个左逆已经足够排除共轭，不额外把不相似当成假设。 -/
theorem no_inverse_conjugacy (S T : RealMatrix) (hTS : T * S = 1) :
    T * C * S ≠ J := by
  intro h
  apply J_ne_C
  calc
    J = T * C * S := h.symm
    _ = C := by simpa [C] using hTS

/-- 对真正可逆的矩阵单位，也不可能有逆共轭将 I₂ 变成 J。 -/
theorem no_unit_conjugacy (S : RealMatrixˣ) :
    (↑(S⁻¹) : RealMatrix) * C * (↑S : RealMatrix) ≠ J := by
  apply no_inverse_conjugacy
  exact S.inv_mul

/-- 若要求 I₂ S=S J，则左乘 S 的左逆同样产生矛盾。 -/
theorem no_left_invertible_intertwiner (S T : RealMatrix) (hTS : T * S = 1) :
    C * S ≠ S * J := by
  intro h
  have hSJ : S * J = S := by simpa [C] using h.symm
  have hJ : J = C := by
    calc
      J = (T * S) * J := by rw [hTS, Matrix.one_mul]
      _ = T * (S * J) := Matrix.mul_assoc T S J
      _ = T * S := by rw [hSJ]
      _ = C := by simpa [C] using hTS
  exact J_ne_C hJ

/-- 单位矩阵在特征值1处的移位矩阵为零，核是整个实平面。 -/
theorem identity_shift_kernel (x : RealVector) :
    (C - C) *ᵥ x = 0 := by simp

/-- J-I 的作用是把第二坐标送到第一坐标，并把第二坐标清零。 -/
theorem jordan_shift_apply (x : RealVector) :
    (J - C) *ᵥ x = ![x 1, 0] := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, J, C]

theorem jordan_shift_kernel_iff (x : RealVector) :
    (J - C) *ᵥ x = 0 ↔ x 1 = 0 := by
  rw [jordan_shift_apply]
  constructor
  · intro h
    have h0 := congrArg (fun y : RealVector => y 0) h
    simpa using h0
  · intro h
    funext i
    fin_cases i <;> simp [h]

/-- 完整核空间的向量参数表示，严格呈现一条直线。 -/
theorem jordan_shift_kernel_parameter (x : RealVector) :
    (J - C) *ᵥ x = 0 ↔ ∃ t : ℝ, x = ![t, 0] := by
  rw [jordan_shift_kernel_iff]
  constructor
  · intro h
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp [h]
  · rintro ⟨t, h⟩
    rw [h]
    rfl

/-- 同一个向量给出两核不同的显式见证。 -/
theorem different_shift_kernels_witness :
    (C - C) *ᵥ (![0, 1] : RealVector) = 0 ∧
    (J - C) *ᵥ (![0, 1] : RealVector) ≠ 0 := by
  constructor
  · exact identity_shift_kernel _
  · intro h
    have h1 := (jordan_shift_kernel_iff (![0, 1] : RealVector)).mp h
    norm_num at h1

theorem identity_eigenvalue_one (x : RealVector) : C *ᵥ x = x := by simp [C]

theorem jordan_apply (x : RealVector) : J *ᵥ x = ![x 0 + x 1, x 1] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, J]

/-- Jordan 块在 λ=1 时的整个特征向量方程。 -/
theorem jordan_eigenvalue_one_iff (x : RealVector) :
    J *ᵥ x = x ↔ x 1 = 0 := by
  rw [jordan_apply]
  constructor
  · intro h
    have h0 := congrArg (fun y : RealVector => y 0) h
    change x 0 + x 1 = x 0 at h0
    linarith only [h0]
  · intro h
    funext i
    fin_cases i <;> simp [h]

/-- 例2.6的结论：同一真实特征多项式不推出可逆共轭相似。 -/
theorem same_charpoly_but_no_similarity :
    C.charpoly = J.charpoly ∧
    ∀ S T : RealMatrix, T * S = 1 → T * C * S ≠ J :=
  ⟨same_characteristic_polynomial, no_inverse_conjugacy⟩

end
end SpectralExample.Example26Algebra

#print axioms SpectralExample.Example26Algebra.C_charpoly
#print axioms SpectralExample.Example26Algebra.J_charpoly
#print axioms SpectralExample.Example26Algebra.same_characteristic_polynomial
#print axioms SpectralExample.Example26Algebra.J_ne_C
#print axioms SpectralExample.Example26Algebra.no_inverse_conjugacy
#print axioms SpectralExample.Example26Algebra.no_unit_conjugacy
#print axioms SpectralExample.Example26Algebra.no_left_invertible_intertwiner
#print axioms SpectralExample.Example26Algebra.identity_shift_kernel
#print axioms SpectralExample.Example26Algebra.jordan_shift_apply
#print axioms SpectralExample.Example26Algebra.jordan_shift_kernel_iff
#print axioms SpectralExample.Example26Algebra.jordan_shift_kernel_parameter
#print axioms SpectralExample.Example26Algebra.different_shift_kernels_witness
#print axioms SpectralExample.Example26Algebra.identity_eigenvalue_one
#print axioms SpectralExample.Example26Algebra.jordan_eigenvalue_one_iff
#print axioms SpectralExample.Example26Algebra.same_charpoly_but_no_similarity
