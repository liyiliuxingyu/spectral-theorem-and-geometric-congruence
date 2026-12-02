import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 例 1.5：正交旋转保持椭圆弧长

使用真实的二维欧氏空间、三角参数曲线和其导数。
这里的弧长由欧氏速度在递增参数区间上的积分给出。
对任意两端点的恒等式也成立；端点逆序时积分带符号。
-/
namespace SpectralExample.Example15

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def vec (x y : ℝ) : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

def a : ℝ := 1 / Real.sqrt 6
def r : ℝ := 1 / Real.sqrt 5

def rotate (p : Plane) : Plane :=
  vec (2 * r * p 0 - r * p 1) (r * p 0 + 2 * r * p 1)

def gamma (t : ℝ) : Plane := vec (a * Real.cos t) (Real.sin t)
def velocity (t : ℝ) : Plane := vec (-a * Real.sin t) (Real.cos t)
def eta (t : ℝ) : Plane := rotate (gamma t)

theorem a_sq : a ^ 2 = 1 / 6 := by
  unfold a
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

theorem r_sq : r ^ 2 = 1 / 5 := by
  unfold r
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

theorem norm_vec (x y : ℝ) : ‖vec x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [vec, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem rotate_preserves_norm (p : Plane) : ‖rotate p‖ = ‖p‖ := by
  rw [rotate, norm_vec, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  congr 1
  calc
    _ = 5 * r ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2) := by ring
    _ = _ := by rw [r_sq]; ring

theorem rotate_preserves_distance (p q : Plane) : dist (rotate p) (rotate q) = dist p q := by
  have h : rotate p - rotate q = rotate (p - q) := by
    ext i
    fin_cases i <;> simp [rotate, vec] <;> ring
  simp only [dist_eq_norm, h, rotate_preserves_norm]

private theorem hasDerivAt_vec {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => vec (f s) (g s)) (vec f' g') t := by
  have hpi : HasDerivAt (fun s => ![f s, g s]) ![f', g'] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hpi

theorem gamma_hasDerivAt (t : ℝ) : HasDerivAt gamma (velocity t) t := by
  simpa [gamma, velocity, neg_mul] using
    hasDerivAt_vec ((Real.hasDerivAt_cos t).const_mul a) (Real.hasDerivAt_sin t)

theorem eta_hasDerivAt (t : ℝ) : HasDerivAt eta (rotate (velocity t)) t := by
  have hx := (Real.hasDerivAt_cos t).const_mul a
  have hy := Real.hasDerivAt_sin t
  simpa [eta, gamma, velocity, rotate, vec, neg_mul] using
    hasDerivAt_vec ((hx.const_mul (2 * r)).sub (hy.const_mul r))
      ((hx.const_mul r).add (hy.const_mul (2 * r)))

theorem gamma_deriv (t : ℝ) : deriv gamma t = velocity t :=
  (gamma_hasDerivAt t).deriv

theorem eta_deriv (t : ℝ) : deriv eta t = rotate (velocity t) :=
  (eta_hasDerivAt t).deriv

theorem speed_formula (t : ℝ) :
    ‖deriv gamma t‖ = Real.sqrt ((1 / 6 : ℝ) * (Real.sin t) ^ 2 + (Real.cos t) ^ 2) := by
  rw [gamma_deriv, velocity, norm_vec]
  congr 1
  calc
    _ = a ^ 2 * (Real.sin t) ^ 2 + (Real.cos t) ^ 2 := by ring
    _ = _ := by rw [a_sq]

theorem speed_preserved (t : ℝ) : ‖deriv eta t‖ = ‖deriv gamma t‖ := by
  rw [eta_deriv, gamma_deriv, rotate_preserves_norm]

theorem gamma_on_ellipse (t : ℝ) :
    6 * (gamma t 0) ^ 2 + (gamma t 1) ^ 2 = 1 := by
  simp only [gamma, vec, WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    _ = 6 * a ^ 2 * (Real.cos t) ^ 2 + (Real.sin t) ^ 2 := by ring
    _ = (Real.sin t) ^ 2 + (Real.cos t) ^ 2 := by rw [a_sq]; ring
    _ = 1 := Real.sin_sq_add_cos_sq t

theorem eta_on_ellipse (t : ℝ) :
    5 * (eta t 0) ^ 2 + 4 * eta t 0 * eta t 1 + 2 * (eta t 1) ^ 2 = 1 := by
  calc
    _ = 5 * r ^ 2 * (6 * (gamma t 0) ^ 2 + (gamma t 1) ^ 2) := by
      simp [eta, rotate, vec]
      ring
    _ = 1 := by rw [r_sq, gamma_on_ellipse]; norm_num

theorem speed_continuous : Continuous (fun t : ℝ => ‖deriv gamma t‖) := by
  simp_rw [speed_formula]
  exact ((continuous_const.mul (Real.continuous_sin.pow 2)).add
    (Real.continuous_cos.pow 2)).sqrt

theorem speed_integrable (s t : ℝ) :
    IntervalIntegrable (fun u => ‖deriv gamma u‖) MeasureTheory.volume s t :=
  speed_continuous.intervalIntegrable s t

theorem rotated_speed_integrable (s t : ℝ) :
    IntervalIntegrable (fun u => ‖deriv eta u‖) MeasureTheory.volume s t := by
  simpa only [speed_preserved] using speed_integrable s t

/-- 递增区间时这就是通常的弧长；逆序时本定义为有向积分。 -/
def lengthIntegral (curve : ℝ → Plane) (s t : ℝ) : ℝ :=
  ∫ u in s..t, ‖deriv curve u‖

theorem interval_lengths_equal (s t : ℝ) :
    lengthIntegral eta s t = lengthIntegral gamma s t := by
  unfold lengthIntegral
  apply intervalIntegral.integral_congr
  intro u _
  exact speed_preserved u

theorem interval_length_formula (s t : ℝ) :
    lengthIntegral gamma s t =
      ∫ u in s..t, Real.sqrt ((1 / 6 : ℝ) * (Real.sin u) ^ 2 + (Real.cos u) ^ 2) := by
  unfold lengthIntegral
  apply intervalIntegral.integral_congr
  intro u _
  exact speed_formula u

theorem quarter_lengths_equal :
    lengthIntegral eta 0 (Real.pi / 2) = lengthIntegral gamma 0 (Real.pi / 2) :=
  interval_lengths_equal _ _

theorem quarter_length_formula :
    lengthIntegral eta 0 (Real.pi / 2) =
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt ((1 / 6 : ℝ) * (Real.sin u) ^ 2 + (Real.cos u) ^ 2) := by
  rw [quarter_lengths_equal, interval_length_formula]

theorem full_lengths_equal :
    lengthIntegral eta 0 (2 * Real.pi) = lengthIntegral gamma 0 (2 * Real.pi) :=
  interval_lengths_equal _ _

theorem quarter_endpoints : gamma 0 = vec a 0 ∧ gamma (Real.pi / 2) = vec 0 1 := by
  simp [gamma]

theorem full_curve_closes : gamma (2 * Real.pi) = gamma 0 ∧ eta (2 * Real.pi) = eta 0 := by
  simp [gamma, eta]

end
end SpectralExample.Example15

#print axioms SpectralExample.Example15.rotate_preserves_norm
#print axioms SpectralExample.Example15.rotate_preserves_distance
#print axioms SpectralExample.Example15.gamma_hasDerivAt
#print axioms SpectralExample.Example15.eta_hasDerivAt
#print axioms SpectralExample.Example15.gamma_deriv
#print axioms SpectralExample.Example15.eta_deriv
#print axioms SpectralExample.Example15.speed_formula
#print axioms SpectralExample.Example15.speed_preserved
#print axioms SpectralExample.Example15.gamma_on_ellipse
#print axioms SpectralExample.Example15.eta_on_ellipse
#print axioms SpectralExample.Example15.speed_continuous
#print axioms SpectralExample.Example15.speed_integrable
#print axioms SpectralExample.Example15.rotated_speed_integrable
#print axioms SpectralExample.Example15.interval_lengths_equal
#print axioms SpectralExample.Example15.interval_length_formula
#print axioms SpectralExample.Example15.quarter_lengths_equal
#print axioms SpectralExample.Example15.quarter_length_formula
#print axioms SpectralExample.Example15.full_lengths_equal
#print axioms SpectralExample.Example15.quarter_endpoints
#print axioms SpectralExample.Example15.full_curve_closes
