import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# 例4.2：具体函数的真实三角积分和傅里叶投影数值

这里在连续实函数上直接计算 Mathlib 的区间积分，采用 (2π)⁻¹ 归一化。
本文件不把有限系数模型冒称为全 L² 空间；全 L² 的等价类和投影由包装模块接通。
-/

open scoped Interval
open Real

namespace SpectralExample.Example42
noncomputable section

def e0 (_ : ℝ) : ℝ := 1
def c1 (t : ℝ) : ℝ := Real.cos t
def s1 (t : ℝ) : ℝ := Real.sin t
def e1 (t : ℝ) : ℝ := Real.sqrt 2 * Real.cos t
def e2 (t : ℝ) : ℝ := Real.sqrt 2 * Real.sin t
def residual (t : ℝ) : ℝ := Real.sin (2 * t)
def pf (t : ℝ) : ℝ := 3 + 2 * Real.cos t
def f (t : ℝ) : ℝ := 3 + 2 * Real.cos t + Real.sin (2 * t)

def mean (g : ℝ → ℝ) : ℝ := (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..2 * Real.pi, g t
def inner (g h : ℝ → ℝ) : ℝ := mean (fun t => g t * h t)

@[fun_prop]
theorem continuous_e0 : Continuous e0 := by unfold e0; fun_prop
@[fun_prop]
theorem continuous_c1 : Continuous c1 := by unfold c1; fun_prop
@[fun_prop]
theorem continuous_s1 : Continuous s1 := by unfold s1; fun_prop
@[fun_prop]
theorem continuous_e1 : Continuous e1 := by unfold e1; fun_prop
@[fun_prop]
theorem continuous_e2 : Continuous e2 := by unfold e2; fun_prop
@[fun_prop]
theorem continuous_residual : Continuous residual := by unfold residual; fun_prop
@[fun_prop]
theorem continuous_pf : Continuous pf := by unfold pf; fun_prop
@[fun_prop]
theorem continuous_f : Continuous f := by unfold f; fun_prop

theorem f_decomposition : f = fun t => pf t + residual t := rfl
theorem residual_eq_sub : residual = fun t => f t - pf t := by
  funext t
  simp only [f, pf, residual]
  ring

theorem inner_comm (g h : ℝ → ℝ) : inner g h = inner h g := by
  unfold inner
  congr 1
  funext t
  exact mul_comm _ _

theorem inner_const_mul_left (a : ℝ) (g h : ℝ → ℝ) :
    inner (fun t => a * g t) h = a * inner g h := by
  unfold inner mean
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem inner_const_mul_right (a : ℝ) (g h : ℝ → ℝ) :
    inner g (fun t => a * h t) = a * inner g h := by
  rw [inner_comm, inner_const_mul_left, inner_comm h g]

theorem inner_add_left (g h k : ℝ → ℝ)
    (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    inner (fun t => g t + h t) k = inner g k + inner h k := by
  unfold inner mean
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add
    ((hg.mul hk).intervalIntegrable _ _) ((hh.mul hk).intervalIntegrable _ _)]
  ring

theorem inner_add_right (g h k : ℝ → ℝ)
    (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    inner g (fun t => h t + k t) = inner g h + inner g k := by
  rw [inner_comm, inner_add_left h k g hh hk hg, inner_comm h g, inner_comm k g]

private theorem sin_endpoint (k : ℕ) : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
  simpa using Real.sin_add_nat_mul_two_pi 0 k

theorem integral_sin_frequency (k : ℕ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin ((k : ℝ) * t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin (by exact_mod_cast hk)]
  rw [_root_.integral_sin]
  simp [Real.cos_nat_mul_two_pi]

theorem integral_cos_frequency (k : ℕ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos ((k : ℝ) * t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by exact_mod_cast hk)]
  rw [_root_.integral_cos]
  simp [sin_endpoint]

theorem integral_residual :
    (∫ t in (0 : ℝ)..2 * Real.pi, residual t) = 0 :=
  integral_sin_frequency 2 (by decide)

theorem integral_cos_square :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t ^ 2) = Real.pi := by
  rw [_root_.integral_cos_sq]
  simp [Real.sin_two_pi]

theorem integral_sin_square :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin t ^ 2) = Real.pi := by
  rw [_root_.integral_sin_sq]
  simp [Real.sin_two_pi]

theorem integral_residual_square :
    (∫ t in (0 : ℝ)..2 * Real.pi, residual t ^ 2) = Real.pi := by
  change (∫ t in (0 : ℝ)..2 * Real.pi, (fun u : ℝ => Real.sin u ^ 2) (2 * t)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.sin u ^ 2) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [_root_.integral_sin_sq]
  have hperiod : Real.sin ((2 : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using sin_endpoint 2
  rw [hperiod]
  simp [smul_eq_mul]

theorem integral_cos_sin :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t * Real.sin t) = 0 := by
  simp_rw [mul_comm (Real.cos _) (Real.sin _)]
  rw [_root_.integral_sin_mul_cos₁]
  simp [Real.sin_two_pi]

private theorem cos_sin_two (t : ℝ) :
    Real.cos t * Real.sin (2 * t) = (Real.sin (3 * t) + Real.sin t) / 2 := by
  have ha := Real.sin_add (2 * t) t
  have hs := Real.sin_sub (2 * t) t
  rw [show 2*t+t=3*t by ring] at ha
  rw [show 2*t-t=t by ring] at hs
  nlinarith only [ha, hs]

private theorem sin_sin_two (t : ℝ) :
    Real.sin t * Real.sin (2 * t) = (Real.cos t - Real.cos (3 * t)) / 2 := by
  have ha := Real.cos_add (2 * t) t
  have hs := Real.cos_sub (2 * t) t
  rw [show 2*t+t=3*t by ring] at ha
  rw [show 2*t-t=t by ring] at hs
  nlinarith only [ha, hs]

theorem integral_cos_residual :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t * residual t) = 0 := by
  simp_rw [residual, cos_sin_two]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun t : ℝ => Real.sin (3*t))).intervalIntegrable _ _)
      (Real.continuous_sin.intervalIntegrable _ _)]
  have h3 : (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (3*t)) = 0 := by
    simpa using integral_sin_frequency 3 (by decide)
  rw [h3]
  have h := integral_sin_frequency 1 (by decide)
  simp only [Nat.cast_one, one_mul] at h
  rw [h]
  norm_num

theorem integral_sin_residual :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin t * residual t) = 0 := by
  simp_rw [residual, sin_sin_two]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (Real.continuous_cos.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => Real.cos (3*t))).intervalIntegrable _ _)]
  have h3 : (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (3*t)) = 0 := by
    simpa using integral_cos_frequency 3 (by decide)
  rw [h3]
  have h := integral_cos_frequency 1 (by decide)
  simp only [Nat.cast_one, one_mul] at h
  rw [h]
  norm_num

theorem inner_e0_residual : inner e0 residual = 0 := by
  simp [inner, mean, e0, integral_residual]

theorem inner_e1_residual : inner e1 residual = 0 := by
  unfold inner mean e1
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_cos_residual]
  simp

theorem inner_e2_residual : inner e2 residual = 0 := by
  unfold inner mean e2
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_sin_residual]
  simp

theorem inner_residual_residual : inner residual residual = 1 / 2 := by
  unfold inner mean
  simp_rw [← pow_two]
  rw [integral_residual_square]
  field_simp [Real.pi_ne_zero]
  ring

theorem inner_e0_e0 : inner e0 e0 = 1 := by
  simp [inner, mean, e0, Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]
  ring

theorem inner_c1_c1 : inner c1 c1 = 1 / 2 := by
  unfold inner mean c1
  simp_rw [← pow_two]
  rw [integral_cos_square]
  field_simp [Real.pi_ne_zero]
  ring

theorem inner_s1_s1 : inner s1 s1 = 1 / 2 := by
  unfold inner mean s1
  simp_rw [← pow_two]
  rw [integral_sin_square]
  field_simp [Real.pi_ne_zero]
  ring

theorem inner_e0_c1 : inner e0 c1 = 0 := by
  unfold inner mean e0 c1
  simp only [one_mul]
  rw [_root_.integral_cos]
  simp [Real.sin_two_pi]

theorem inner_e0_s1 : inner e0 s1 = 0 := by
  unfold inner mean e0 s1
  simp only [one_mul]
  rw [_root_.integral_sin]
  simp [Real.cos_two_pi]

theorem inner_c1_s1 : inner c1 s1 = 0 := by
  unfold inner mean c1 s1
  rw [integral_cos_sin]
  simp

theorem inner_e1_e1 : inner e1 e1 = 1 := by
  change inner (fun t => Real.sqrt 2 * c1 t) (fun t => Real.sqrt 2 * c1 t) = 1
  rw [inner_const_mul_left, inner_const_mul_right, inner_c1_c1]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [hs]

theorem inner_e2_e2 : inner e2 e2 = 1 := by
  change inner (fun t => Real.sqrt 2 * s1 t) (fun t => Real.sqrt 2 * s1 t) = 1
  rw [inner_const_mul_left, inner_const_mul_right, inner_s1_s1]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [hs]

theorem inner_e0_e1 : inner e0 e1 = 0 := by
  change inner e0 (fun t => Real.sqrt 2 * c1 t) = 0
  rw [inner_const_mul_right, inner_e0_c1]
  ring

theorem inner_e0_e2 : inner e0 e2 = 0 := by
  change inner e0 (fun t => Real.sqrt 2 * s1 t) = 0
  rw [inner_const_mul_right, inner_e0_s1]
  ring

theorem inner_e1_e2 : inner e1 e2 = 0 := by
  change inner (fun t => Real.sqrt 2 * c1 t) (fun t => Real.sqrt 2 * s1 t) = 0
  rw [inner_const_mul_left, inner_const_mul_right, inner_c1_s1]
  ring

private theorem pf_expand : pf = fun t => 3 * e0 t + 2 * c1 t := by
  funext t
  simp [pf, e0, c1]

theorem inner_pf_e0 : inner pf e0 = 3 := by
  rw [pf_expand, inner_add_left _ _ _ (by fun_prop) (by fun_prop) continuous_e0,
    inner_const_mul_left, inner_const_mul_left, inner_e0_e0, inner_comm c1 e0,
    inner_e0_c1]
  ring

theorem inner_pf_c1 : inner pf c1 = 1 := by
  rw [pf_expand, inner_add_left _ _ _ (by fun_prop) (by fun_prop) continuous_c1,
    inner_const_mul_left, inner_const_mul_left, inner_e0_c1, inner_c1_c1]
  ring

theorem inner_pf_s1 : inner pf s1 = 0 := by
  rw [pf_expand, inner_add_left _ _ _ (by fun_prop) (by fun_prop) continuous_s1,
    inner_const_mul_left, inner_const_mul_left, inner_e0_s1, inner_c1_s1]
  ring

theorem inner_pf_e1 : inner pf e1 = Real.sqrt 2 := by
  change inner pf (fun t => Real.sqrt 2 * c1 t) = Real.sqrt 2
  rw [inner_const_mul_right, inner_pf_c1]
  ring

theorem inner_pf_e2 : inner pf e2 = 0 := by
  change inner pf (fun t => Real.sqrt 2 * s1 t) = 0
  rw [inner_const_mul_right, inner_pf_s1]
  ring

theorem inner_pf_residual : inner pf residual = 0 := by
  rw [pf_expand, inner_add_left _ _ _ (by fun_prop) (by fun_prop) continuous_residual,
    inner_const_mul_left, inner_const_mul_left, inner_e0_residual]
  have hc : inner c1 residual = 0 := by
    unfold inner mean c1
    rw [integral_cos_residual]
    simp
  rw [hc]
  ring

theorem inner_pf_pf : inner pf pf = 11 := by
  conv_rhs => rw [show (11 : ℝ) = 3 * 3 + 2 * 1 by norm_num]
  conv_lhs => arg 2; rw [pf_expand]
  rw [inner_add_right _ _ _ continuous_pf (by fun_prop) (by fun_prop),
    inner_const_mul_right, inner_const_mul_right, inner_pf_e0, inner_pf_c1]

theorem inner_f_e0 : inner f e0 = 3 := by
  rw [f_decomposition,
    inner_add_left pf residual e0 continuous_pf continuous_residual continuous_e0,
    inner_pf_e0, inner_comm residual e0, inner_e0_residual]
  ring

theorem inner_f_e1 : inner f e1 = Real.sqrt 2 := by
  rw [f_decomposition,
    inner_add_left pf residual e1 continuous_pf continuous_residual continuous_e1,
    inner_pf_e1, inner_comm residual e1, inner_e1_residual]
  ring

theorem inner_f_e2 : inner f e2 = 0 := by
  rw [f_decomposition,
    inner_add_left pf residual e2 continuous_pf continuous_residual continuous_e2,
    inner_pf_e2, inner_comm residual e2, inner_e2_residual]
  ring

def projectionFormula (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  inner g e0 * e0 t + inner g e1 * e1 t + inner g e2 * e2 t

theorem projection_f : projectionFormula f = pf := by
  funext t
  unfold projectionFormula
  rw [inner_f_e0, inner_f_e1, inner_f_e2]
  unfold e0 e1 e2 pf
  simp only [mul_one, zero_mul, add_zero]
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem inner_f_f : inner f f = 23 / 2 := by
  conv_lhs => arg 1; rw [f_decomposition]
  rw [inner_add_left pf residual f continuous_pf continuous_residual continuous_f]
  rw [f_decomposition,
    inner_add_right pf pf residual continuous_pf continuous_pf continuous_residual,
    inner_add_right residual pf residual continuous_residual continuous_pf continuous_residual,
    inner_pf_pf, inner_pf_residual, inner_comm residual pf, inner_pf_residual,
    inner_residual_residual]
  norm_num

/-- 原始积分与本文件归一化平均之间的精确关系。 -/
theorem integral_eq_two_pi_mul_mean (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, g t) = 2 * Real.pi * mean g := by
  unfold mean
  field_simp [Real.pi_ne_zero]

theorem integral_product_eq (g h : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, g t * h t) = 2 * Real.pi * inner g h :=
  integral_eq_two_pi_mul_mean _

theorem integral_square_eq (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, g t ^ 2) = 2 * Real.pi * inner g g := by
  simpa only [pow_two] using integral_product_eq g g

theorem integral_pf_square :
    (∫ t in (0 : ℝ)..2 * Real.pi, pf t ^ 2) = 22 * Real.pi := by
  rw [integral_square_eq, inner_pf_pf]
  ring

theorem integral_f_square :
    (∫ t in (0 : ℝ)..2 * Real.pi, f t ^ 2) = 23 * Real.pi := by
  rw [integral_square_eq, inner_f_f]
  ring

theorem integral_f_e0 :
    (∫ t in (0 : ℝ)..2 * Real.pi, f t * e0 t) = 6 * Real.pi := by
  rw [integral_product_eq, inner_f_e0]
  ring

theorem integral_f_e1 :
    (∫ t in (0 : ℝ)..2 * Real.pi, f t * e1 t) =
      2 * Real.pi * Real.sqrt 2 := by
  rw [integral_product_eq, inner_f_e1]

theorem integral_f_e2 :
    (∫ t in (0 : ℝ)..2 * Real.pi, f t * e2 t) = 0 := by
  rw [integral_product_eq, inner_f_e2]
  ring

end
end SpectralExample.Example42

#print axioms SpectralExample.Example42.integral_cos_residual
#print axioms SpectralExample.Example42.integral_sin_residual
#print axioms SpectralExample.Example42.inner_e0_e0
#print axioms SpectralExample.Example42.inner_e1_e1
#print axioms SpectralExample.Example42.inner_e2_e2
#print axioms SpectralExample.Example42.inner_e0_e1
#print axioms SpectralExample.Example42.inner_e0_e2
#print axioms SpectralExample.Example42.inner_e1_e2
#print axioms SpectralExample.Example42.inner_e0_residual
#print axioms SpectralExample.Example42.inner_e1_residual
#print axioms SpectralExample.Example42.inner_e2_residual
#print axioms SpectralExample.Example42.inner_residual_residual
#print axioms SpectralExample.Example42.inner_pf_pf
#print axioms SpectralExample.Example42.inner_f_e0
#print axioms SpectralExample.Example42.inner_f_e1
#print axioms SpectralExample.Example42.inner_f_e2
#print axioms SpectralExample.Example42.projection_f
#print axioms SpectralExample.Example42.inner_f_f
#print axioms SpectralExample.Example42.integral_pf_square
#print axioms SpectralExample.Example42.integral_residual_square
#print axioms SpectralExample.Example42.integral_f_square
