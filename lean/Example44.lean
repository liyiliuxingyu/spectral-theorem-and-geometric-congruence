import Kernel44
import RankTwo44
import Compact44

/-! 例 4.4：将二维运算落实到给定积分核与真实 L² 特征函数，并刻画全部单位解。 -/
namespace SpectralExample.Example44
open Kernel44
open scoped InnerProductSpace
noncomputable section
def φ6 := comb (2/Real.sqrt 5) (1/Real.sqrt 5)
def φ1 := comb (-1/Real.sqrt 5) (2/Real.sqrt 5)
private theorem smul_comb (t c d : ℝ) : t • comb c d = comb (t*c) (t*d) := by
  simp only [comb, smul_add,smul_smul]

theorem axis_six {x : H} (h : T x = (6:ℝ) • x) : ∃ t : ℝ, x = t • φ6 := by
  have eq := congrArg a h
  have ha : a (T x) = 5*a x+2*b x := by rw [action,(coeff_comb _ _).1]
  change a (T x) = a ((6:ℝ) • x) at eq
  rw [ha,map_smul,smul_eq_mul] at eq
  have hab : a x=2*b x := by linarith
  refine ⟨b x*Real.sqrt 5,?_⟩
  have hback : x = (1/6:ℝ) • T x := by rw [h,smul_smul];norm_num
  conv_lhs => rw [hback]
  rw [action,φ6,smul_comb,smul_comb,hab]
  congr 1 <;> field_simp <;> ring

theorem axis_one {x : H} (h : T x = x) : ∃ t : ℝ, x = t • φ1 := by
  have eq := congrArg a h
  change a (T x) = a x at eq
  rw [action,(coeff_comb _ _).1] at eq
  have hab : b x= -2*a x := by linarith
  refine ⟨-a x*Real.sqrt 5,?_⟩
  conv_lhs => rw [← h]
  rw [action,φ1,smul_comb,hab]
  congr 1 <;> field_simp <;> ring

theorem unit_multiple {x φ : H} (hφ : ‖φ‖=1) (hx : ‖x‖=1) (h : ∃ t:ℝ, x=t • φ) :
    x=φ ∨ x = -φ := by
  obtain ⟨t,rfl⟩ := h
  rw [norm_smul,Real.norm_eq_abs,hφ,mul_one] at hx
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with ht|ht
  · rw [ht,one_smul]; exact Or.inl rfl
  · rw [ht,neg_smul,one_smul]; exact Or.inr rfl
theorem compact : IsCompactOperator T :=
  Compact44.compact_pair _ _ _ _
theorem rank_le_two : Module.finrank ℝ (LinearMap.range T.toLinearMap) ≤ 2 :=
  Compact44.pair_rank_le_two _ _ _ _

theorem eigenvectors : T φ6 = (6:ℝ) • φ6 ∧ T φ1 = φ1 :=
  RankTwo44.eigenvectors u v gramUU gramUV gramVV

theorem orthonormal : ‖φ6‖=1 ∧ ‖φ1‖=1 ∧ ⟪φ6,φ1⟫_ℝ=0 :=
  RankTwo44.orthonormal_eigenvectors u v gramUU gramUV gramVV

theorem nonzero_eigenvalues (l : ℝ) (hl : l≠0) :
    (∃ x : H, x≠0 ∧ T x=l • x) ↔ l=6 ∨ l=1 :=
  RankTwo44.nonzero_eigenvalues u v gramUU gramUV gramVV l hl

theorem unit_eigenfunctions (x : H) (hx : ‖x‖=1) :
    (T x=(6:ℝ) • x ↔ x=φ6 ∨ x= -φ6) ∧ (T x=x ↔ x=φ1 ∨ x= -φ1) := by
  constructor
  · constructor
    · exact fun h => unit_multiple orthonormal.1 hx (axis_six h)
    · rintro (rfl|rfl)
      · exact eigenvectors.1
      · rw [map_neg,eigenvectors.1,smul_neg]
  · constructor
    · exact fun h => unit_multiple orthonormal.2.1 hx (axis_one h)
    · rintro (rfl|rfl)
      · exact eigenvectors.2
      · rw [map_neg,eigenvectors.2]

theorem solution_iff (f : H) : f+T f=u+v ↔ f=comb (1/14) (2/7) :=
  RankTwo44.solution_iff u v gramUU gramUV gramVV f

theorem check_solution : T (comb (1/14) (2/7)) = comb (13/14) (5/7) := by
  rw [T_comb]
  norm_num

theorem solution_function :
    ⇑(comb (1/14) (2/7)) =ᵐ[μ] (fun t => 1/14+(2/7)*vfun t) :=
  comb_ae _ _

end
end SpectralExample.Example44
#print axioms SpectralExample.Example44.axis_six
#print axioms SpectralExample.Example44.axis_one
#print axioms SpectralExample.Example44.unit_multiple
#print axioms SpectralExample.Example44.compact
#print axioms SpectralExample.Example44.rank_le_two
#print axioms SpectralExample.Example44.eigenvectors
#print axioms SpectralExample.Example44.orthonormal
#print axioms SpectralExample.Example44.nonzero_eigenvalues
#print axioms SpectralExample.Example44.unit_eigenfunctions
#print axioms SpectralExample.Example44.solution_iff
#print axioms SpectralExample.Example44.check_solution
#print axioms SpectralExample.Example44.solution_function
