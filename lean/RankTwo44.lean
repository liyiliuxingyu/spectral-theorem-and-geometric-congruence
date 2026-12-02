import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! 例 4.4 的二维计算部分。所有结论在任意实内积空间上成立；
在具体的函数空间中须另行验证积分表示以及两个基函数的 Gram 矩阵。 -/
namespace SpectralExample.RankTwo44
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (u v : E)

def comb (c d : ℝ) : E := c • u+d • v
def T : E →L[ℝ] E :=
  ((5:ℝ) • innerSL ℝ u+(2:ℝ) • innerSL ℝ v).smulRight u +
  ((2:ℝ) • innerSL ℝ u+(2:ℝ) • innerSL ℝ v).smulRight v

theorem T_apply (x : E) : T u v x =
    comb u v (5*⟪u,x⟫_ℝ+2*⟪v,x⟫_ℝ) (2*⟪u,x⟫_ℝ+2*⟪v,x⟫_ℝ) := by
  simp [T,comb,ContinuousLinearMap.smulRight_apply,smul_eq_mul,innerSL_apply]

def phi6 : E := comb u v (2/Real.sqrt 5) (1/Real.sqrt 5)
def phi1 : E := comb u v (-1/Real.sqrt 5) (2/Real.sqrt 5)
def solution : E := comb u v (1/14) (2/7)

variable (hu : ⟪u,u⟫_ℝ=1) (huv : ⟪u,v⟫_ℝ=0) (hv : ⟪v,v⟫_ℝ=1)
include hu huv hv

theorem coeff_comb (c d : ℝ) :
    ⟪u,comb u v c d⟫_ℝ=c ∧ ⟪v,comb u v c d⟫_ℝ=d := by
  have hvu := (real_inner_comm u v).trans huv
  simp [comb,inner_add_right,inner_smul_right,hu,huv,hvu,hv]

theorem inner_comb (c d e f : ℝ) : ⟪comb u v c d,comb u v e f⟫_ℝ=c*e+d*f := by
  rw [show comb u v c d=c • u+d • v from rfl,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,(coeff_comb u v hu huv hv e f).1,(coeff_comb u v hu huv hv e f).2]

theorem T_comb (c d : ℝ) : T u v (comb u v c d) = comb u v (5*c+2*d) (2*c+2*d) := by
  rw [T_apply,(coeff_comb u v hu huv hv c d).1,(coeff_comb u v hu huv hv c d).2]

theorem eigenvectors :
    T u v (phi6 u v)=(6:ℝ) • phi6 u v ∧ T u v (phi1 u v)=phi1 u v := by
  constructor
  · unfold phi6; rw [T_comb u v hu huv hv];unfold comb;module
  · unfold phi1; rw [T_comb u v hu huv hv];unfold comb;module

theorem orthonormal_eigenvectors :
    ‖phi6 u v‖=1 ∧ ‖phi1 u v‖=1 ∧ ⟪phi6 u v,phi1 u v⟫_ℝ=0 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn : Real.sqrt 5 ≠ 0 := by positivity
  have i6 : ⟪phi6 u v,phi6 u v⟫_ℝ=1 := by
    unfold phi6;rw [inner_comb u v hu huv hv];field_simp; nlinarith
  have i1 : ⟪phi1 u v,phi1 u v⟫_ℝ=1 := by
    unfold phi1;rw [inner_comb u v hu huv hv];field_simp; nlinarith
  rw [real_inner_self_eq_norm_sq] at i6 i1
  refine ⟨by nlinarith [norm_nonneg (phi6 u v)],by nlinarith [norm_nonneg (phi1 u v)],?_⟩
  unfold phi6 phi1;rw [inner_comb u v hu huv hv];ring

theorem nonzero_eigenvalues (l : ℝ) (hl : l≠0) :
    (∃ x : E,x≠0 ∧ T u v x=l • x) ↔ l=6 ∨ l=1 := by
  constructor
  · rintro ⟨x,hx,he⟩
    let a := ⟪u,x⟫_ℝ
    let b := ⟪v,x⟫_ℝ
    have h1 := congrArg (fun y : E => ⟪u,y⟫_ℝ) he
    have h2 := congrArg (fun y : E => ⟪v,y⟫_ℝ) he
    change ⟪u,T u v x⟫_ℝ = ⟪u,l • x⟫_ℝ at h1
    change ⟪v,T u v x⟫_ℝ = ⟪v,l • x⟫_ℝ at h2
    rw [T_apply,(coeff_comb u v hu huv hv _ _).1,inner_smul_right] at h1
    rw [T_apply,(coeff_comb u v hu huv hv _ _).2,inner_smul_right] at h2
    change 5*a+2*b=l*a at h1
    change 2*a+2*b=l*b at h2
    by_contra! hc
    have hplus : (l-6)*(2*a+b)=0 := by nlinarith only [h1,h2]
    have hminus : (l-1)*(-a+2*b)=0 := by nlinarith only [h1,h2]
    have hp := (mul_eq_zero.mp hplus).resolve_left (sub_ne_zero.mpr hc.1)
    have hm := (mul_eq_zero.mp hminus).resolve_left (sub_ne_zero.mpr hc.2)
    have ha : ⟪u,x⟫_ℝ=0 := by change a=0;linarith
    have hb : ⟪v,x⟫_ℝ=0 := by change b=0;linarith
    have hz : l • x = 0 := by rw [← he,T_apply,ha,hb];simp [comb]
    exact hx ((smul_eq_zero.mp hz).resolve_left hl)
  · rintro (rfl|rfl)
    · refine ⟨phi6 u v,?_,(eigenvectors u v hu huv hv).1⟩
      intro hz
      have h := (orthonormal_eigenvectors u v hu huv hv).1
      simp [hz] at h
    · refine ⟨phi1 u v,?_,?_⟩
      · intro hz
        have h := (orthonormal_eigenvectors u v hu huv hv).2.1
        simp [hz] at h
      · simpa using (eigenvectors u v hu huv hv).2

theorem solution_iff (x : E) :
    x+T u v x=u+v ↔ x=solution u v := by
  constructor
  · intro h
    have h1 := congrArg (fun y : E => ⟪u,y⟫_ℝ) h
    have h2 := congrArg (fun y : E => ⟪v,y⟫_ℝ) h
    change ⟪u,x+T u v x⟫_ℝ=⟪u,u+v⟫_ℝ at h1
    change ⟪v,x+T u v x⟫_ℝ=⟪v,u+v⟫_ℝ at h2
    rw [inner_add_right,inner_add_right,T_apply,(coeff_comb u v hu huv hv _ _).1,hu,huv] at h1
    rw [inner_add_right,inner_add_right,T_apply,(coeff_comb u v hu huv hv _ _).2, (real_inner_comm u v).trans huv,hv] at h2
    have ha : ⟪u,x⟫_ℝ=1/14 := by linarith
    have hb : ⟪v,x⟫_ℝ=2/7 := by linarith
    calc
      x = u+v-T u v x := (eq_sub_iff_add_eq).mpr h
      _ = solution u v := by rw [T_apply,ha,hb];unfold solution comb;module
  · rintro rfl
    unfold solution
    rw [T_comb u v hu huv hv]
    unfold comb
    module

end
end SpectralExample.RankTwo44
#print axioms SpectralExample.RankTwo44.T_apply
#print axioms SpectralExample.RankTwo44.coeff_comb
#print axioms SpectralExample.RankTwo44.inner_comb
#print axioms SpectralExample.RankTwo44.T_comb
#print axioms SpectralExample.RankTwo44.eigenvectors
#print axioms SpectralExample.RankTwo44.orthonormal_eigenvectors
#print axioms SpectralExample.RankTwo44.nonzero_eigenvalues
#print axioms SpectralExample.RankTwo44.solution_iff
