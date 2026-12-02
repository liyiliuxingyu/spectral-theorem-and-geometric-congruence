import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! 例 4.4：Lebesgue 区间上的实 L²、核的积分表示和正交 Gram 矩阵。
采用 (0,1]，与闭区间的差只有零测的端点。 -/
namespace SpectralExample.Kernel44
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

def μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
instance : IsFiniteMeasure μ := by unfold μ; infer_instance
abbrev H := Lp ℝ 2 μ
def vfun (t : ℝ) := Real.sqrt 3 * (2*t-1)
theorem vcont : Continuous vfun := by unfold vfun; fun_prop
def hu : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const 1
def hv : MemLp vfun 2 μ := by
  apply MemLp.of_bound vcont.aestronglyMeasurable (Real.sqrt 3)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
  have ht0 := ht.1
  have ht1 := ht.2
  rw [Real.norm_eq_abs,vfun,abs_mul,abs_of_nonneg (Real.sqrt_nonneg 3)]
  calc
   _ ≤ Real.sqrt 3 * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (Real.sqrt_nonneg 3)
   _ = _ := mul_one _
def u : H := hu.toLp _
def v : H := hv.toLp _

theorem int_v : (∫ t in (0:ℝ)..1, vfun t) = 0 := by
  unfold vfun
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun _ : ℝ => (1:ℝ)) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    integral_id,intervalIntegral.integral_const]
  norm_num

theorem int_vv : (∫ t in (0:ℝ)..1, vfun t * vfun t) = 1 := by
  let F := fun x : ℝ => 4*x^3-6*x^2+3*x
  have hd (x:ℝ) : HasDerivAt F (vfun x * vfun x) x := by
    have h := ((((hasDerivAt_id x).pow 3).const_mul 4).sub
      (((hasDerivAt_id x).pow 2).const_mul 6)).add ((hasDerivAt_id x).const_mul 3)
    convert h using 1
    simp only [vfun,id_eq,Nat.cast_ofNat]
    calc
      _ = (Real.sqrt 3)^2*(2*x-1)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) ((vcont.mul vcont).intervalIntegrable _ _)]
  norm_num [F]

theorem inner_reps (x y : H) (f g : ℝ → ℝ) (hx : ⇑x =ᵐ[μ] f) (hy : ⇑y =ᵐ[μ] g) :
    ⟪x,y⟫_ℝ = ∫ t, f t * g t ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,hy] with t ht hs
  rw [ht,hs];exact mul_comm _ _

theorem gramUU : ⟪u,u⟫_ℝ = 1 := by
  rw [inner_reps u u _ _ hu.coeFn_toLp hu.coeFn_toLp]
  change (∫ _ : ℝ in Ioc (0:ℝ) 1, 1*1) = 1
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),intervalIntegral.integral_const]
  norm_num
theorem gramUV : ⟪u,v⟫_ℝ = 0 := by
  rw [inner_reps u v _ _ hu.coeFn_toLp hv.coeFn_toLp]
  simpa only [one_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),μ] using int_v
theorem gramVU : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,gramUV]
theorem gramVV : ⟪v,v⟫_ℝ = 1 := by
  rw [inner_reps v v _ _ hv.coeFn_toLp hv.coeFn_toLp]
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),μ] using int_vv

def a : H →L[ℝ] ℝ := innerSL ℝ u
def b : H →L[ℝ] ℝ := innerSL ℝ v
def comb (c d : ℝ) : H := c • u + d • v
def T : H →L[ℝ] H := ((5:ℝ) • a + (2:ℝ) • b).smulRight u + ((2:ℝ) • a + (2:ℝ) • b).smulRight v

theorem action (f : H) : T f = comb (5*a f+2*b f) (2*a f+2*b f) := by
  simp [T,comb,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
theorem coeff_comb (c d : ℝ) : a (comb c d) = c ∧ b (comb c d) = d := by
  simp [a,b,comb,innerSL_apply,inner_add_right,inner_smul_right,gramUU,gramUV,gramVU,gramVV]
theorem T_comb (c d : ℝ) : T (comb c d) = comb (5*c+2*d) (2*c+2*d) := by
  rw [action,(coeff_comb c d).1,(coeff_comb c d).2]

theorem range_exact (y : H) : y ∈ LinearMap.range T.toLinearMap ↔ ∃ c d : ℝ, y = comb c d := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_,_,action f⟩
  · rintro ⟨c,d,rfl⟩
    refine ⟨comb ((c-d)/3) ((5*d-2*c)/6),?_⟩
    change T (comb _ _) = _
    rw [T_comb]
    congr 1 <;> ring

theorem comb_ae (c d : ℝ) : ⇑(comb c d) =ᵐ[μ] (fun t => c+d*vfun t) := by
  filter_upwards [Lp.coeFn_add (c • u) (d • v),Lp.coeFn_smul c u,Lp.coeFn_smul d v,
    hu.coeFn_toLp,hv.coeFn_toLp] with t h h1 h2 h3 h4
  change (c • u+d • v : H) t = _
  change (c • u+d • v : H) t = (c • u : H) t+(d • v : H) t at h
  change (c • u : H) t = c*u t at h1
  change (d • v : H) t = d*v t at h2
  change u t = 1 at h3
  change v t = vfun t at h4
  rw [h,h1,h2,h3,h4,mul_one]

def kernel (s t : ℝ) : ℝ := 5+2*vfun t+2*vfun s+2*vfun s*vfun t
theorem integral_kernel (f : H) (s : ℝ) :
    (∫ t in (0:ℝ)..1, kernel s t * f t) =
      (5*a f+2*b f)+(2*a f+2*b f)*vfun s := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  change (∫ t, kernel s t * f t ∂μ) = _
  have hfa : a f = ∫ t, f t ∂μ := by
    simpa [a,innerSL_apply] using (inner_reps u f _ _ hu.coeFn_toLp Filter.EventuallyEq.rfl)
  have hfb : b f = ∫ t, vfun t*f t ∂μ :=
    inner_reps v f _ _ hv.coeFn_toLp Filter.EventuallyEq.rfl
  have hi : Integrable (fun t => f t) μ := (Lp.memLp f).integrable (by norm_num)
  have hj : Integrable (fun t => vfun t*f t) μ := hv.integrable_mul (Lp.memLp f)
  calc
    _ = ∫ t, (5+2*vfun s)*f t+(2+2*vfun s)*(vfun t*f t) ∂μ := by
      apply integral_congr_ae; filter_upwards with t;unfold kernel;ring
    _ = _ := by rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
                     integral_const_mul,←hfa,←hfb];ring

theorem integral_operator (f : H) :
    ⇑(T f) =ᵐ[μ] (fun s => ∫ t in (0:ℝ)..1, kernel s t * f t) := by
  rw [action]
  simpa only [integral_kernel] using comb_ae (5*a f+2*b f) (2*a f+2*b f)

theorem self_adjoint_inner (f g : H) : ⟪T f,g⟫_ℝ = ⟪f,T g⟫_ℝ := by
  rw [action,action]
  simp only [comb,inner_add_left,inner_smul_left,inner_add_right,inner_smul_right,
    RCLike.conj_to_real,a,b,innerSL_apply]
  rw [real_inner_comm f u,real_inner_comm f v]
  ring

theorem self_adjoint : ContinuousLinearMap.adjoint T = T :=
  ((ContinuousLinearMap.eq_adjoint_iff T T).mpr self_adjoint_inner).symm

end
end SpectralExample.Kernel44
#print axioms SpectralExample.Kernel44.int_v
#print axioms SpectralExample.Kernel44.int_vv
#print axioms SpectralExample.Kernel44.inner_reps
#print axioms SpectralExample.Kernel44.gramUU
#print axioms SpectralExample.Kernel44.gramUV
#print axioms SpectralExample.Kernel44.gramVU
#print axioms SpectralExample.Kernel44.gramVV
#print axioms SpectralExample.Kernel44.action
#print axioms SpectralExample.Kernel44.coeff_comb
#print axioms SpectralExample.Kernel44.T_comb
#print axioms SpectralExample.Kernel44.range_exact
#print axioms SpectralExample.Kernel44.comb_ae
#print axioms SpectralExample.Kernel44.integral_kernel
#print axioms SpectralExample.Kernel44.integral_operator
#print axioms SpectralExample.Kernel44.self_adjoint
