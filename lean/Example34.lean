import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 例 3.4：diag(6,1,1) 的正交稳定子

所有矩阵都是真实的 Mathlib 实矩阵。稳定等价于交换，交换排除不同
特征空间间的混合；右下角整个 O(2) 块则保留。最后给出有理旋转
cos=3/5、sin=4/5，展示重特征空间内的真正混合与二次型保持。
-/

namespace SpectralExample.Example34
open scoped Matrix
noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec3 := Fin 3 → ℝ

def Orthogonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  U.transpose * U = 1 ∧ U * U.transpose = 1

def D : Mat3 := Matrix.diagonal ![6, 1, 1]
def tailBlock (U : Mat3) : Mat2 := fun i j => U i.succ j.succ
def blockMatrix (epsilon : ℝ) (W : Mat2) : Mat3 :=
  !![epsilon, 0, 0; 0, W 0 0, W 0 1; 0, W 1 0, W 1 1]

def ZeroCrossEntries (U : Mat3) : Prop :=
  U 0 1 = 0 ∧ U 0 2 = 0 ∧ U 1 0 = 0 ∧ U 2 0 = 0

/-- 对正交 U，稳定 D 等价于与 D 交换。 -/
theorem stabilizes_iff_commutes (U : Mat3) (hU : Orthogonal U) :
    U * D * U.transpose = D ↔ U * D = D * U := by
  constructor
  · intro h
    have hm := congrArg (fun M : Mat3 => M * U) h
    simpa only [Matrix.mul_assoc, hU.1, Matrix.mul_one] using hm
  · intro h
    rw [h, Matrix.mul_assoc, hU.2, Matrix.mul_one]

/-- 6 与 1 不同，所以第一行列的四个交叉项全部消失。 -/
theorem commutes_iff_zeroCrossEntries (U : Mat3) :
    U * D = D * U ↔ ZeroCrossEntries U := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Mat3 => M 0 1) h
    have h02 := congrArg (fun M : Mat3 => M 0 2) h
    have h10 := congrArg (fun M : Mat3 => M 1 0) h
    have h20 := congrArg (fun M : Mat3 => M 2 0) h
    simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at h01 h02 h10 h20
    exact ⟨by linarith only [h01], by linarith only [h02],
      by linarith only [h10], by linarith only [h20]⟩
  · rintro ⟨h01, h02, h10, h20⟩
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, h01, h02, h10, h20]
    ring

/-- 没有交叉项时，正交性的右下角正是通常的 O(2) 条件。 -/
theorem tailBlock_orthogonal (U : Mat3) (hU : Orthogonal U)
    (hz : ZeroCrossEntries U) : Orthogonal (tailBlock U) := by
  rcases hz with ⟨h01, h02, h10, h20⟩
  have ht (i : Fin 2) : U 0 i.succ = 0 := by
    fin_cases i <;> assumption
  have hl (i : Fin 2) : U i.succ 0 = 0 := by
    fin_cases i <;> assumption
  constructor
  · funext i j
    have h := congrArg (fun M : Mat3 => M i.succ j.succ) hU.1
    change (U.transpose * U) i.succ j.succ = (1 : Mat3) i.succ j.succ at h
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simpa [tailBlock, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.succ_inj, ht] using h
  · funext i j
    have h := congrArg (fun M : Mat3 => M i.succ j.succ) hU.2
    change (U * U.transpose) i.succ j.succ = (1 : Mat3) i.succ j.succ at h
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simpa [tailBlock, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.succ_inj, hl] using h

/-- 一维特征空间上的正交作用只能是正向或反向。 -/
theorem first_entry_sign (U : Mat3) (hU : Orthogonal U)
    (hz : ZeroCrossEntries U) : U 0 0 = 1 ∨ U 0 0 = -1 := by
  rcases hz with ⟨_, _, h10, h20⟩
  have h := congrArg (fun M : Mat3 => M 0 0) hU.1
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, h10, h20] at h
  have hf : (U 0 0 - 1) * (U 0 0 + 1) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · exact Or.inl (by linarith only [h₁])
  · exact Or.inr (by linarith only [h₂])

theorem recover_blockMatrix (U : Mat3) (hz : ZeroCrossEntries U) :
    U = blockMatrix (U 0 0) (tailBlock U) := by
  rcases hz with ⟨h01, h02, h10, h20⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockMatrix, tailBlock, h01, h02, h10, h20]

theorem blockMatrix_commutes (epsilon : ℝ) (W : Mat2) :
    blockMatrix epsilon W * D = D * blockMatrix epsilon W := by
  apply (commutes_iff_zeroCrossEntries _).mpr
  simp [ZeroCrossEntries, blockMatrix]

/-- 全部正交稳定子的精确分类：epsilon=±1，右下角 W 属于 O(2)。 -/
theorem orthogonal_stabilizer_classification (U : Mat3) (hU : Orthogonal U) :
    U * D * U.transpose = D ↔
      ∃ (epsilon : ℝ) (W : Mat2),
        (epsilon = 1 ∨ epsilon = -1) ∧ Orthogonal W ∧ U = blockMatrix epsilon W := by
  constructor
  · intro h
    have hz := (commutes_iff_zeroCrossEntries U).mp
      ((stabilizes_iff_commutes U hU).mp h)
    exact ⟨U 0 0, tailBlock U, first_entry_sign U hU hz,
      tailBlock_orthogonal U hU hz, recover_blockMatrix U hz⟩
  · rintro ⟨epsilon, W, _, _, h⟩
    apply (stabilizes_iff_commutes U hU).mpr
    rw [h]
    exact blockMatrix_commutes epsilon W

/-- 所有允许的参数都确实给出正交矩阵，无须预设构造结果正交。 -/
theorem blockMatrix_orthogonal (epsilon : ℝ) (W : Mat2)
    (he : epsilon = 1 ∨ epsilon = -1) (hW : Orthogonal W) :
    Orthogonal (blockMatrix epsilon W) := by
  have he2 : epsilon * epsilon = 1 := by
    rcases he with h | h <;> rw [h] <;> norm_num
  have hc00 := congrArg (fun M : Mat2 => M 0 0) hW.1
  have hc01 := congrArg (fun M : Mat2 => M 0 1) hW.1
  have hc11 := congrArg (fun M : Mat2 => M 1 1) hW.1
  have hr00 := congrArg (fun M : Mat2 => M 0 0) hW.2
  have hr01 := congrArg (fun M : Mat2 => M 0 1) hW.2
  have hr11 := congrArg (fun M : Mat2 => M 1 1) hW.2
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at hc00 hc01 hc11 hr00 hr01 hr11
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [blockMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, he2]
  all_goals nlinarith only [hc00, hc01, hc11, hr00, hr01, hr11]

/-- 不带预设正交性的完整参数化，双向刻画整个正交稳定子。 -/
theorem full_stabilizer_classification (U : Mat3) :
    (Orthogonal U ∧ U * D * U.transpose = D) ↔
      ∃ (epsilon : ℝ) (W : Mat2),
        (epsilon = 1 ∨ epsilon = -1) ∧ Orthogonal W ∧ U = blockMatrix epsilon W := by
  constructor
  · rintro ⟨hU, h⟩
    exact (orthogonal_stabilizer_classification U hU).mp h
  · rintro ⟨epsilon, W, he, hW, rfl⟩
    have hU := blockMatrix_orthogonal epsilon W he hW
    exact ⟨hU, (stabilizes_iff_commutes _ hU).mpr (blockMatrix_commutes epsilon W)⟩

/-- 具体的非平凡平面旋转：两个系数均非零。 -/
def mixingPlane : Mat2 := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]
def mixing : Mat3 := blockMatrix 1 mixingPlane

theorem mixing_orthogonal : Orthogonal mixing := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [mixing, blockMatrix, mixingPlane, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.transpose_apply]

theorem mixing_stabilizes : mixing * D * mixing.transpose = D := by
  apply (stabilizes_iff_commutes mixing mixing_orthogonal).mpr
  exact blockMatrix_commutes 1 mixingPlane

theorem mixing_apply (x : Vec3) :
    mixing *ᵥ x = ![x 0, (3 / 5) * x 1 - (4 / 5) * x 2,
      (4 / 5) * x 1 + (3 / 5) * x 2] := by
  funext i
  fin_cases i <;>
    simp [mixing, blockMatrix, mixingPlane, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  ring

/-- 原来的 y 方向同时产生非零 y、z 分量，而 x 方向保持。 -/
theorem mixing_witness :
    mixing *ᵥ (![0, 1, 0] : Vec3) = ![0, 3 / 5, 4 / 5] ∧
    (mixing *ᵥ (![0, 1, 0] : Vec3)) 1 ≠ 0 ∧
    (mixing *ᵥ (![0, 1, 0] : Vec3)) 2 ≠ 0 := by
  rw [mixing_apply]
  change (![0, (3 / 5) * 1 - (4 / 5) * 0, (4 / 5) * 1 + (3 / 5) * 0] : Vec3) =
    ![0, 3 / 5, 4 / 5] ∧
      (3 / 5 : ℝ) * 1 - (4 / 5) * 0 ≠ 0 ∧
      (4 / 5 : ℝ) * 1 + (3 / 5) * 0 ≠ 0
  norm_num

def quadratic (x : Vec3) : ℝ := 6 * (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

/-- 对每个实点成立，因此特别保持椭球 6x²+y²+z²=1。 -/
theorem mixing_preserves_quadratic (x : Vec3) :
    quadratic (mixing *ᵥ x) = quadratic x := by
  rw [mixing_apply]
  change 6 * (x 0) ^ 2 + ((3 / 5) * x 1 - (4 / 5) * x 2) ^ 2 +
    ((4 / 5) * x 1 + (3 / 5) * x 2) ^ 2 = quadratic x
  unfold quadratic
  ring

/-- 与正文对应的45度旋转，s=1/√2。 -/
def diagonalUnit : ℝ := 1 / Real.sqrt 2
def rotation45Plane : Mat2 := !![diagonalUnit, -diagonalUnit; diagonalUnit, diagonalUnit]
def rotation45 : Mat3 := blockMatrix 1 rotation45Plane

theorem diagonalUnit_sq : diagonalUnit ^ 2 = (1 / 2 : ℝ) := by
  unfold diagonalUnit
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem rotation45Plane_orthogonal : Orthogonal rotation45Plane := by
  have hs := diagonalUnit_sq
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotation45Plane, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  all_goals nlinarith only [hs]

theorem rotation45_orthogonal : Orthogonal rotation45 :=
  blockMatrix_orthogonal 1 rotation45Plane (Or.inl rfl) rotation45Plane_orthogonal

theorem rotation45_stabilizes : rotation45 * D * rotation45.transpose = D :=
  (stabilizes_iff_commutes rotation45 rotation45_orthogonal).mpr
    (blockMatrix_commutes 1 rotation45Plane)

theorem rotation45_apply (x : Vec3) :
    rotation45 *ᵥ x =
      ![x 0, (x 1 - x 2) / Real.sqrt 2, (x 1 + x 2) / Real.sqrt 2] := by
  funext i
  fin_cases i <;>
    simp [rotation45, blockMatrix, rotation45Plane, diagonalUnit, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
  all_goals ring

end
end SpectralExample.Example34

#print axioms SpectralExample.Example34.stabilizes_iff_commutes
#print axioms SpectralExample.Example34.commutes_iff_zeroCrossEntries
#print axioms SpectralExample.Example34.tailBlock_orthogonal
#print axioms SpectralExample.Example34.first_entry_sign
#print axioms SpectralExample.Example34.orthogonal_stabilizer_classification
#print axioms SpectralExample.Example34.blockMatrix_orthogonal
#print axioms SpectralExample.Example34.full_stabilizer_classification
#print axioms SpectralExample.Example34.mixing_orthogonal
#print axioms SpectralExample.Example34.mixing_stabilizes
#print axioms SpectralExample.Example34.mixing_apply
#print axioms SpectralExample.Example34.mixing_witness
#print axioms SpectralExample.Example34.mixing_preserves_quadratic
#print axioms SpectralExample.Example34.rotation45Plane_orthogonal
#print axioms SpectralExample.Example34.rotation45_orthogonal
#print axioms SpectralExample.Example34.rotation45_stabilizes
#print axioms SpectralExample.Example34.rotation45_apply
