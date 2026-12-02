import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# 例1.3：二次项控制三次余项，原点为严格局部极小

采用真实欧氏空间 EuclideanSpace ℝ (Fin 2) 的二范数。
证明单位开球内任意非零点的严格不等式，并给出邻域滤子意义的严格极小。
最后核验沿所有方向的真实一、二阶导数；不把手填的矩阵冒充微分证明。
-/
open scoped Topology

namespace SpectralExample.Example13

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)
def quadratic (p : E) : ℝ := 5 * p 0 ^ 2 + 4 * p 0 * p 1 + 2 * p 1 ^ 2
def cubic (p : E) : ℝ := p 0 ^ 3
def f (p : E) : ℝ := quadratic p + cubic p
def along (v : E) (t : ℝ) : ℝ := f (t • v)

theorem f_zero : f (0 : E) = 0 := by simp [f, quadratic, cubic]

theorem norm_sq_coordinates (p : E) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) p

theorem norm_eq_coordinate_radius (p : E) : ‖p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [← norm_sq_coordinates]
  exact (Real.sqrt_sq (norm_nonneg p)).symm

theorem quadratic_lower_gap (p : E) :
    quadratic p - ‖p‖ ^ 2 = (2 * p 0 + p 1) ^ 2 := by
  rw [norm_sq_coordinates]
  simp only [quadratic]
  ring

theorem quadratic_upper_gap (p : E) :
    6 * ‖p‖ ^ 2 - quadratic p = (p 0 - 2 * p 1) ^ 2 := by
  rw [norm_sq_coordinates]
  simp only [quadratic]
  ring

theorem quadratic_bounds (p : E) : ‖p‖ ^ 2 ≤ quadratic p ∧ quadratic p ≤ 6 * ‖p‖ ^ 2 := by
  constructor
  · have h := sq_nonneg (2 * p 0 + p 1)
    rw [← quadratic_lower_gap] at h
    linarith
  · have h := sq_nonneg (p 0 - 2 * p 1)
    rw [← quadratic_upper_gap] at h
    linarith

theorem quadratic_equality_directions (p : E) :
    (quadratic p = ‖p‖ ^ 2 ↔ 2 * p 0 + p 1 = 0) ∧
    (quadratic p = 6 * ‖p‖ ^ 2 ↔ p 0 = 2 * p 1) := by
  constructor
  · rw [← sub_eq_zero, quadratic_lower_gap, sq_eq_zero_iff]
  · constructor
    · intro h
      have hz : (p 0 - 2 * p 1) ^ 2 = 0 := by
        rw [← quadratic_upper_gap, h]
        ring
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro h
      have hz : 6 * ‖p‖ ^ 2 - quadratic p = 0 := by
        rw [quadratic_upper_gap, h]
        ring
      linarith

theorem coordinate_abs_le_norm (p : E) : |p 0| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p 0

theorem cubic_abs_bound (p : E) : |cubic p| ≤ ‖p‖ ^ 3 := by
  simpa only [cubic, abs_pow] using
    pow_le_pow_left₀ (abs_nonneg (p 0)) (coordinate_abs_le_norm p) 3

/-- 明确的二次-三次双侧估计，在整个欧氏平面上成立。 -/
theorem exact_remainder_bounds (p : E) :
    ‖p‖ ^ 2 * (1 - ‖p‖) ≤ f p - f 0 ∧
    f p - f 0 ≤ 6 * ‖p‖ ^ 2 + ‖p‖ ^ 3 := by
  have hq := quadratic_bounds p
  have hc := abs_le.mp (cubic_abs_bound p)
  rw [f_zero]
  simp only [f, sub_zero]
  constructor <;> nlinarith only [hq.1, hq.2, hc.1, hc.2]

/-- 半径1的球中，每个非零点都比原点函数值大。 -/
theorem punctured_unit_ball (p : E) (hp : p ≠ 0) (hb : p ∈ Metric.ball (0 : E) 1) :
    f 0 < f p := by
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hr1 : ‖p‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hb
  have hpositive : 0 < ‖p‖ ^ 2 * (1 - ‖p‖) :=
    mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hr1)
  have hbound := (exact_remainder_bounds p).1
  linarith only [hpositive, hbound]

theorem punctured_unit_positive (p : E) (hp : p ≠ 0) (hb : p ∈ Metric.ball (0 : E) 1) :
    0 < f p := by
  simpa only [f_zero] using punctured_unit_ball p hp hb

/-- 明确半径，严格局部极小的通常量词形式。 -/
theorem strict_minimum_radius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : E, p ≠ 0 → dist p 0 < ε → f 0 < f p := by
  refine ⟨1, by norm_num, ?_⟩
  intro p hp hdist
  exact punctured_unit_ball p hp hdist

/-- 严格性以真正的原点邻域表示，没有假设结论成立。 -/
theorem strict_local_minimum :
    ∀ᶠ p : E in 𝓝 (0 : E), p ≠ 0 → f 0 < f p := by
  apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1))
  intro p hb hp
  exact punctured_unit_ball p hp hb

theorem local_minimum : IsLocalMin f (0 : E) := by
  show ∀ᶠ p : E in 𝓝 (0 : E), f 0 ≤ f p
  apply strict_local_minimum.mono
  intro p hp
  by_cases hzero : p = 0
  · subst p
    exact le_refl (f (0 : E))
  · exact le_of_lt (hp hzero)

theorem along_formula (v : E) (t : ℝ) :
    along v t = quadratic v * t ^ 2 + (v 0) ^ 3 * t ^ 3 := by
  simp only [along, f, quadratic, cubic, PiLp.smul_apply, smul_eq_mul]
  ring

theorem hasDerivAt_along (v : E) (t : ℝ) :
    HasDerivAt (along v) (2 * quadratic v * t + 3 * (v 0) ^ 3 * t ^ 2) t := by
  have h1 := HasDerivAt.const_mul (quadratic v) ((hasDerivAt_id t).pow 2)
  have h2 := HasDerivAt.const_mul ((v 0) ^ 3) ((hasDerivAt_id t).pow 3)
  convert HasDerivAt.add h1 h2 using 1
  · funext s
    exact along_formula v s
  · simp only [id_eq]
    ring

theorem along_derivative (v : E) (t : ℝ) :
    deriv (along v) t = 2 * quadratic v * t + 3 * (v 0) ^ 3 * t ^ 2 :=
  (hasDerivAt_along v t).deriv

/-- 沿任意实方向的一阶导数确实为零。 -/
theorem first_directional_derivative_zero (v : E) :
    HasDerivAt (along v) 0 0 := by
  simpa using hasDerivAt_along v 0

/-- 二阶方向导数是二次型的两倍；此处对真实的 deriv 再求导。 -/
theorem hasDerivAt_second_along (v : E) :
    HasDerivAt (fun t => deriv (along v) t) (2 * quadratic v) 0 := by
  have h1 := HasDerivAt.const_mul (2 * quadratic v) (hasDerivAt_id (0 : ℝ))
  have h2 := HasDerivAt.const_mul (3 * (v 0) ^ 3) ((hasDerivAt_id (0 : ℝ)).pow 2)
  convert HasDerivAt.add h1 h2 using 1
  · funext s
    rw [along_derivative]
    simp only [id_eq]
  · simp only [id_eq]
    ring

theorem second_directional_form (v : E) :
    deriv (fun t => deriv (along v) t) 0 =
      10 * v 0 ^ 2 + 8 * v 0 * v 1 + 4 * v 1 ^ 2 := by
  rw [(hasDerivAt_second_along v).deriv]
  simp only [quadratic]
  ring

theorem second_directional_bounds (v : E) :
    2 * ‖v‖ ^ 2 ≤ deriv (fun t => deriv (along v) t) 0 ∧
    deriv (fun t => deriv (along v) t) 0 ≤ 12 * ‖v‖ ^ 2 := by
  rw [(hasDerivAt_second_along v).deriv]
  have h := quadratic_bounds v
  constructor <;> linarith only [h.1, h.2]

end
end SpectralExample.Example13

#print axioms SpectralExample.Example13.norm_sq_coordinates
#print axioms SpectralExample.Example13.norm_eq_coordinate_radius
#print axioms SpectralExample.Example13.quadratic_bounds
#print axioms SpectralExample.Example13.quadratic_equality_directions
#print axioms SpectralExample.Example13.cubic_abs_bound
#print axioms SpectralExample.Example13.exact_remainder_bounds
#print axioms SpectralExample.Example13.punctured_unit_ball
#print axioms SpectralExample.Example13.punctured_unit_positive
#print axioms SpectralExample.Example13.strict_minimum_radius
#print axioms SpectralExample.Example13.strict_local_minimum
#print axioms SpectralExample.Example13.local_minimum
#print axioms SpectralExample.Example13.along_formula
#print axioms SpectralExample.Example13.hasDerivAt_along
#print axioms SpectralExample.Example13.first_directional_derivative_zero
#print axioms SpectralExample.Example13.hasDerivAt_second_along
#print axioms SpectralExample.Example13.second_directional_form
#print axioms SpectralExample.Example13.second_directional_bounds
