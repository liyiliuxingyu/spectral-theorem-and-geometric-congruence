import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# 例 3.2：四个直角旋转下的轨道与稳定子

使用实际 Mathlib 实矩阵及主动左作用 U·M=UMUᵀ。
明确枚举四个互不相同的旋转，验证其为 R 的0、1、2、3次幂。
轨道与稳定子是精确的集合等式，不只是四次抽查的文字结论。
-/
open scoped Matrix

namespace SpectralExample.Example32

noncomputable section

abbrev RealMatrix := Matrix (Fin 2) (Fin 2) ℝ
abbrev RealVector := Fin 2 → ℝ

def A : RealMatrix := !![5, 2; 2, 2]
def B : RealMatrix := !![2, -2; -2, 5]
def quarterTurn : RealMatrix := !![0, -1; 1, 0]
def rotation (k : Fin 4) : RealMatrix := ![(1 : RealMatrix), quarterTurn, -1, -quarterTurn] k
def action (U M : RealMatrix) : RealMatrix := U * M * U.transpose
def orbitA : Set RealMatrix := {M | ∃ k : Fin 4, action (rotation k) A = M}
def stabilizerA : Set RealMatrix :=
  {U | ∃ k : Fin 4, U = rotation k ∧ action U A = A}

def quadratic (M : RealMatrix) (x : RealVector) : ℝ := dotProduct x (M *ᵥ x)
def UnitLevel (M : RealMatrix) : Set RealVector := {x | quadratic M x = 1}
def witness : RealVector := ![1 / Real.sqrt 5, 0]

theorem A_ne_B : A ≠ B := by
  intro h
  have h00 := congrArg (fun M : RealMatrix => M 0 0) h
  norm_num [A, B] at h00

theorem action_one (M : RealMatrix) : action 1 M = M := by simp [action]

theorem action_neg (U M : RealMatrix) : action (-U) M = action U M := by
  simp [action, Matrix.transpose_neg]

/-- 左作用次序与矩阵复合一致，右侧变换先做。 -/
theorem action_mul (U V M : RealMatrix) :
    action (U * V) M = action U (action V M) := by
  simp only [action, Matrix.transpose_mul, Matrix.mul_assoc]

theorem quarterTurn_sq : quarterTurn ^ 2 = -(1 : RealMatrix) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]

theorem quarterTurn_cube : quarterTurn ^ 3 = -quarterTurn := by
  calc
    _ = quarterTurn ^ 2 * quarterTurn := by rw [pow_succ]
    _ = -quarterTurn := by rw [quarterTurn_sq]; simp

theorem quarterTurn_four : quarterTurn ^ 4 = (1 : RealMatrix) := by
  calc
    _ = quarterTurn ^ 2 * quarterTurn ^ 2 := by rw [← pow_add]
    _ = 1 := by rw [quarterTurn_sq]; simp

theorem rotation_eq_power (k : Fin 4) : rotation k = quarterTurn ^ k.val := by
  fin_cases k <;> simp [rotation, quarterTurn_sq, quarterTurn_cube]

/-- 枚举中确实有四个不同的旋转，而非带重复的四项列表。 -/
theorem rotation_injective : Function.Injective rotation := by
  intro k l h
  have h00 := congrArg (fun M : RealMatrix => M 0 0) h
  have h01 := congrArg (fun M : RealMatrix => M 0 1) h
  fin_cases k <;> fin_cases l <;>
    norm_num [rotation, quarterTurn] at h00 h01 ⊢

theorem rotations_orthogonal (k : Fin 4) :
    (rotation k).transpose * rotation k = 1 ∧
    rotation k * (rotation k).transpose = 1 := by
  fin_cases k <;> constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotation, quarterTurn, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply]

theorem quarterTurn_action : action quarterTurn A = B := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [action, quarterTurn, A, B, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply]

theorem action_values (k : Fin 4) : action (rotation k) A = A ∨ action (rotation k) A = B := by
  fin_cases k
  · exact Or.inl (by simpa [rotation] using action_one A)
  · exact Or.inr (by simpa [rotation] using quarterTurn_action)
  · exact Or.inl (by simp [rotation, action_neg, action_one])
  · exact Or.inr (by simpa [rotation, action_neg] using quarterTurn_action)

theorem orbit_iff (M : RealMatrix) : M ∈ orbitA ↔ M = A ∨ M = B := by
  constructor
  · rintro ⟨k, h⟩
    simpa only [h] using action_values k
  · rintro (rfl | rfl)
    · exact ⟨0, by simpa [rotation] using action_one A⟩
    · exact ⟨1, by simpa [rotation] using quarterTurn_action⟩

theorem orbit_set : orbitA = {A, B} := by
  apply Set.ext
  intro M
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using orbit_iff M

theorem rotation_fixes_iff (k : Fin 4) :
    action (rotation k) A = A ↔ k = 0 ∨ k = 2 := by
  have hBA : B ≠ A := Ne.symm A_ne_B
  fin_cases k <;> simp [rotation, action_neg, action_one, quarterTurn_action, hBA]

theorem stabilizer_iff (U : RealMatrix) :
    U ∈ stabilizerA ↔ U = 1 ∨ U = -(1 : RealMatrix) := by
  constructor
  · rintro ⟨k, hU, hfix⟩
    have hk : k = 0 ∨ k = 2 := by
      apply (rotation_fixes_iff k).mp
      rw [← hU]
      exact hfix
    rcases hk with h0 | h2
    · subst k
      exact Or.inl (by simpa [rotation] using hU)
    · subst k
      exact Or.inr (by simpa [rotation] using hU)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [rotation], action_one A⟩
    · exact ⟨2, by simp [rotation], by simp [action_neg, action_one]⟩

theorem stabilizer_set : stabilizerA = {(1 : RealMatrix), -(1 : RealMatrix)} := by
  apply Set.ext
  intro U
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using stabilizer_iff U

private theorem witness_sq : (1 / Real.sqrt (5 : ℝ)) ^ 2 = 1 / 5 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

private theorem quadratic_A_axis (t : ℝ) :
    quadratic A (![t, 0] : RealVector) = 5 * t ^ 2 := by
  simp [quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two, A]
  ring

private theorem quadratic_B_axis (t : ℝ) :
    quadratic B (![t, 0] : RealVector) = 2 * t ^ 2 := by
  simp [quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two, B]
  ring

/-- 书中的指定点在原单位椭圆上。 -/
theorem witness_on_A : quadratic A witness = 1 := by
  change quadratic A (![1 / Real.sqrt 5, 0] : RealVector) = 1
  rw [quadratic_A_axis, witness_sq]
  norm_num

/-- 同一点代入新摆法，数值恰为2/5，不能等于1。 -/
theorem witness_on_B : quadratic B witness = 2 / 5 := by
  change quadratic B (![1 / Real.sqrt 5, 0] : RealVector) = 2 / 5
  rw [quadratic_B_axis, witness_sq]
  norm_num

theorem unit_levels_distinct : UnitLevel A ≠ UnitLevel B := by
  intro h
  have hA : witness ∈ UnitLevel A := witness_on_A
  have hB : witness ∈ UnitLevel B := h ▸ hA
  change quadratic B witness = 1 at hB
  rw [witness_on_B] at hB
  norm_num at hB

theorem A_charpoly :
    A.charpoly = (Polynomial.X - (6 : Polynomial ℝ)) * (Polynomial.X - 1) := by
  have h5 : Polynomial.C (5 : ℝ) = (5 : Polynomial ℝ) := Polynomial.C_eq_natCast 5
  have h2 : Polynomial.C (2 : ℝ) = (2 : Polynomial ℝ) := Polynomial.C_eq_natCast 2
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, A, h5, h2]
  ring

theorem B_charpoly :
    B.charpoly = (Polynomial.X - (6 : Polynomial ℝ)) * (Polynomial.X - 1) := by
  have h5 : Polynomial.C (5 : ℝ) = (5 : Polynomial ℝ) := Polynomial.C_eq_natCast 5
  have h2 : Polynomial.C (2 : ℝ) = (2 : Polynomial ℝ) := Polynomial.C_eq_natCast 2
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, B, h5, h2]
  ring

theorem same_characteristic_polynomial : A.charpoly = B.charpoly :=
  A_charpoly.trans B_charpoly.symm

theorem determinants : A.det = 6 ∧ B.det = 6 := by
  norm_num [Matrix.det_fin_two, A, B]

end
end SpectralExample.Example32

#print axioms SpectralExample.Example32.action_mul
#print axioms SpectralExample.Example32.quarterTurn_sq
#print axioms SpectralExample.Example32.quarterTurn_four
#print axioms SpectralExample.Example32.rotation_eq_power
#print axioms SpectralExample.Example32.rotation_injective
#print axioms SpectralExample.Example32.rotations_orthogonal
#print axioms SpectralExample.Example32.quarterTurn_action
#print axioms SpectralExample.Example32.orbit_set
#print axioms SpectralExample.Example32.rotation_fixes_iff
#print axioms SpectralExample.Example32.stabilizer_set
#print axioms SpectralExample.Example32.witness_on_A
#print axioms SpectralExample.Example32.witness_on_B
#print axioms SpectralExample.Example32.unit_levels_distinct
#print axioms SpectralExample.Example32.A_charpoly
#print axioms SpectralExample.Example32.B_charpoly
#print axioms SpectralExample.Example32.same_characteristic_polynomial
#print axioms SpectralExample.Example32.determinants
