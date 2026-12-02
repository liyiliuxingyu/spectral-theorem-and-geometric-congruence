import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! 例 6.5：真正的复圆周积分，逐矩阵元选出谱投影。 -/
namespace SpectralExample.Example65
open Complex Metric Set
open scoped Matrix ComplexConjugate Real
noncomputable section
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def A : Mat := !![5,2;2,2]
def P6 : Mat := !![4/5,2/5;2/5,1/5]
def P1 : Mat := !![1/5,-2/5;-2/5,4/5]
def R (z : ℂ) := (z • (1:Mat) - A)⁻¹

theorem projectors : P6^2=P6 ∧ P1^2=P1 ∧ P6*P1=0 ∧ P1*P6=0 ∧ P6+P1=1 ∧
    P6.conjTranspose=P6 ∧ P1.conjTranspose=P1 ∧ A=(6:ℂ) • P6 + P1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P6,P1,A,pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
      Matrix.conjTranspose_apply]

theorem resolvent_decomposition (z : ℂ) (h6 : z≠6) (h1 : z≠1) :
    R z = (z-6)⁻¹ • P6 + (z-1)⁻¹ • P1 := by
  apply Matrix.inv_eq_right_inv
  ext i j;fin_cases i <;> fin_cases j <;>
    norm_num [P6,P1,A,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [sub_ne_zero.mpr h6,sub_ne_zero.mpr h1] <;> ring

def contour (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : Mat :=
  fun i j => (2*(Real.pi:ℂ)*I)⁻¹ * (∮ z in C(c,r), f z * R z i j)

theorem select_pole (c d U V : ℂ) {r : ℝ} (hr : 0<r) (hd : d∉closedBall c r) :
    (2*(Real.pi:ℂ)*I)⁻¹ * (∮ z in C(c,r), (z-c)⁻¹*U + (z-d)⁻¹*V) = U := by
  let f := fun z : ℂ => U+(z-c)*((z-d)⁻¹*V)
  have hf : DifferentiableOn ℂ f (closedBall c r) := by
    intro z hz
    have hzd : z-d ≠ 0 := sub_ne_zero.mpr (fun h => hd (h ▸ hz))
    dsimp [f]
    fun_prop (disch := assumption)
  have hc : c ∈ ball c r := mem_ball_self hr
  have he := (hf.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hc
  have hcong : (∮ z in C(c,r), (z-c)⁻¹*U + (z-d)⁻¹*V) =
      ∮ z in C(c,r), (z-c)⁻¹ • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hzc : z-c ≠ 0 := sub_ne_zero.mpr (fun h => by
      subst z; exact hr.ne (by simpa using hz))
    change _ = (z-c)⁻¹*(U+(z-c)*((z-d)⁻¹*V))
    rw [mul_add,←mul_assoc,inv_mul_cancel₀ hzc,one_mul]
  rw [hcong]
  simpa only [smul_eq_mul,f,sub_self,zero_mul,add_zero] using he

private theorem one_outside : (1:ℂ)∉closedBall (6:ℂ) 2 := by
  norm_num [mem_closedBall,dist_eq_norm]
private theorem six_outside : (6:ℂ)∉closedBall (1:ℂ) 2 := by
  norm_num [mem_closedBall,dist_eq_norm]
private theorem sphere_ne {c w z : ℂ} {r : ℝ} (hz : z∈sphere c r) (hw : w∉sphere c r) :
    z≠w := fun h => hw (h ▸ hz)

theorem circle_six : contour (fun _ => 1) 6 2 = P6 := by
  ext i j;unfold contour
  rw [← select_pole 6 1 (P6 i j) (P1 i j) (r:=2) (by norm_num) one_outside]
  congr 1
  apply circleIntegral.integral_congr (by norm_num)
  intro z hz
  have h6 := sphere_ne hz (w:=6) (by norm_num [mem_sphere])
  have h1 := sphere_ne hz (fun h => one_outside (sphere_subset_closedBall h))
  simp [resolvent_decomposition z h6 h1]

theorem circle_one : contour (fun _ => 1) 1 2 = P1 := by
  ext i j;unfold contour
  rw [← select_pole 1 6 (P1 i j) (P6 i j) (r:=2) (by norm_num) six_outside]
  congr 1
  apply circleIntegral.integral_congr (by norm_num)
  intro z hz
  have h1 := sphere_ne hz (w:=1) (by norm_num [mem_sphere])
  have h6 := sphere_ne hz (fun h => six_outside (sphere_subset_closedBall h))
  simp [resolvent_decomposition z h6 h1,add_comm]

def eigenline (x : Fin 2 → ℂ) := x 0 = 2*x 1
theorem projection_formula (x : Fin 2 → ℂ) :
    (P6 *ᵥ x) 0 = 2*((2*x 0+x 1)/5) ∧ (P6 *ᵥ x) 1 = (2*x 0+x 1)/5 := by
  constructor <;> simp [P6,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem range_eigenline (x : Fin 2 → ℂ) :
    (∃ y, P6 *ᵥ y = x) ↔ eigenline x := by
  constructor
  · rintro ⟨y,rfl⟩;unfold eigenline;rw [(projection_formula y).1,(projection_formula y).2]
  · intro h
    refine ⟨x,?_⟩;funext j;fin_cases j
    · change (P6 *ᵥ x) 0 = x 0
      rw [(projection_formula x).1];rw [show x 0=2*x 1 from h];ring
    · change (P6 *ᵥ x) 1 = x 1
      rw [(projection_formula x).2];rw [show x 0=2*x 1 from h];ring

theorem eigenspace_six (x : Fin 2 → ℂ) : A *ᵥ x = (6:ℂ) • x ↔ eigenline x := by
  constructor
  · intro h
    have he := congrFun h 1
    have he' : 2*x 0 + 2*x 1 = 6*x 1 := by
      simpa [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using he
    unfold eigenline
    linear_combination he' / 2
  · intro h;funext i;fin_cases i <;>
      simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two,show x 0=2*x 1 from h] <;> ring

end
end SpectralExample.Example65
#print axioms SpectralExample.Example65.projectors
#print axioms SpectralExample.Example65.resolvent_decomposition
#print axioms SpectralExample.Example65.select_pole
#print axioms SpectralExample.Example65.circle_six
#print axioms SpectralExample.Example65.circle_one
#print axioms SpectralExample.Example65.projection_formula
#print axioms SpectralExample.Example65.range_eigenline
#print axioms SpectralExample.Example65.eigenspace_six
