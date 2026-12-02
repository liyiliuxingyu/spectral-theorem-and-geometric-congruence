import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 例 3.6：二元群的非正交表示，及平均内积下的正交化。 -/
open scoped Matrix
namespace SpectralExample.Example36
noncomputable section
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ
def T : Mat := !![1, 2; 0, -1]
def S : Mat := !![1, 0; 0, -1]
def H : Mat := !![1, 1; 1, 3]
def C : Mat := !![1, 1; 0, Real.sqrt 2]
def q (M : Mat) (v : Vec) : ℝ := dotProduct v (M *ᵥ v)

local macro "entries" : tactic =>
  `(tactic| (funext i j; fin_cases i <;> fin_cases j <;>
    norm_num [T, S, H, C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Real.sq_sqrt, ← sq]))

theorem T_square : T*T = 1 := by entries
theorem T_ne_one : T ≠ 1 := by
  intro h
  have := congrArg (fun M : Mat => M 0 1) h
  norm_num [T] at this

/-- 作为矩阵单位构造二元子群，其元素精确为单位元与 T。 -/
def tUnit : Matˣ := ⟨T,T,T_square,T_square⟩
theorem tUnit_square : tUnit * tUnit = 1 := Units.ext T_square
theorem tUnit_ne_one : tUnit ≠ 1 := by
  intro h
  exact T_ne_one (congrArg (fun a : Matˣ => (a : Mat)) h)
def twoGroup : Subgroup Matˣ where
  carrier := {g | g = 1 ∨ g = tUnit}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl|rfl) (rfl|rfl) <;> simp [tUnit_square]
  inv_mem' := by
    rintro a (rfl|rfl)
    · exact Or.inl (inv_one)
    · exact Or.inr (inv_eq_of_mul_eq_one_right tUnit_square)
theorem twoGroup_elements (g : Matˣ) : g ∈ twoGroup ↔ g = 1 ∨ g = tUnit := Iff.rfl

theorem euclidean_witness :
    q 1 (![0,1] : Vec) = 1 ∧ q 1 (T *ᵥ (![0,1] : Vec)) = 5 := by
  norm_num [q,T,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply]
theorem not_orthogonal : T.transpose * T ≠ 1 := by
  intro h
  have := congrArg (fun M : Mat => M 1 1) h
  norm_num [T,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two] at this

theorem average : (1/2 : ℝ) • ((1 : Mat) + T.transpose*T) = H := by entries
theorem invariant : T.transpose*H*T = H := by entries
theorem qH (v : Vec) : q H v = (v 0+v 1)^2+2*(v 1)^2 := by
  simp [q,H,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring
theorem positive (v : Vec) (h : v ≠ 0) : 0 < q H v := by
  rw [qH]
  by_contra! hn
  have hz : v 1 = 0 := by nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
  have hx : v 0 = 0 := by rw [hz] at hn; nlinarith [sq_nonneg (v 0)]
  apply h
  funext i
  fin_cases i
  · exact hx
  · exact hz

theorem gram : C.transpose*C = H := by entries
theorem intertwines : C*T = S*C := by entries
theorem det_C : C.det = Real.sqrt 2 := by simp [C,Matrix.det_fin_two]
theorem invertible_det : IsUnit C.det := by
  rw [det_C,isUnit_iff_ne_zero]
  exact (Real.sqrt_pos.mpr (by norm_num)).ne'
theorem conjugate : C*T*C⁻¹ = S := by
  rw [intertwines, Matrix.mul_assoc, Matrix.mul_nonsing_inv C invertible_det, Matrix.mul_one]
theorem S_orthogonal : S.transpose*S = 1 := by entries
/-- C 与每个向量的坐标，以及 H 度量的平方距离的联系。 -/
theorem coordinates (v : Vec) : C *ᵥ v = ![v 0 + v 1, Real.sqrt 2 * v 1] := by
  funext i
  fin_cases i <;> simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem distance_squared (v w : Vec) : q 1 (C *ᵥ v - C *ᵥ w) = q H (v-w) := by
  rw [coordinates,coordinates,qH]
  simp [q, dotProduct,Fin.sum_univ_two]
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination (v 1-w 1)^2 * h2

end
end SpectralExample.Example36
#print axioms SpectralExample.Example36.T_square
#print axioms SpectralExample.Example36.T_ne_one
#print axioms SpectralExample.Example36.tUnit_ne_one
#print axioms SpectralExample.Example36.twoGroup_elements
#print axioms SpectralExample.Example36.euclidean_witness
#print axioms SpectralExample.Example36.not_orthogonal
#print axioms SpectralExample.Example36.average
#print axioms SpectralExample.Example36.invariant
#print axioms SpectralExample.Example36.qH
#print axioms SpectralExample.Example36.positive
#print axioms SpectralExample.Example36.gram
#print axioms SpectralExample.Example36.intertwines
#print axioms SpectralExample.Example36.det_C
#print axioms SpectralExample.Example36.conjugate
#print axioms SpectralExample.Example36.S_orthogonal
#print axioms SpectralExample.Example36.coordinates
#print axioms SpectralExample.Example36.distance_squared
