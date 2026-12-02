import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 例 5.2：真实欧氏平面上的 Lebesgue 面积。用平方和分解
5x²+4xy+2y²=3x²+2(x+y)²，给出与谱坐标法等价的独立换元。 -/
namespace SpectralExample.Example52
open MeasureTheory Set Matrix
open scoped ENNReal
noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def q (p : Plane) := 5*p 0^2+4*p 0*p 1+2*p 1^2
def E (c : ℝ) := {p : Plane | q p≤c}
def B : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt 3,0;Real.sqrt 2,Real.sqrt 2]
def F : Plane →ₗ[ℝ] Plane := B.toEuclideanLin

theorem coords (p : Plane) :
    F p 0 = Real.sqrt 3*p 0 ∧ F p 1 = Real.sqrt 2*(p 0+p 1) := by
  change (B *ᵥ (fun i => p i)) 0 = _ ∧ (B *ᵥ (fun i => p i)) 1 = _
  simp [B,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_add]

theorem determinant : LinearMap.det F = Real.sqrt 6 := by
  rw [F,Matrix.toEuclideanLin_eq_toLin,LinearMap.det_toLin]
  rw [B,Matrix.det_fin_two_of,zero_mul,sub_zero,←Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
  norm_num

theorem q_eq_norm_sq (p : Plane) : q p = ‖F p‖^2 := by
  have he : ‖F p‖^2 = (F p 0)^2+(F p 1)^2 := by
    simpa [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) (F p)
  rw [he,(coords p).1,(coords p).2,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3),
    Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  unfold q;ring
theorem q_nonneg (p : Plane) : 0 ≤ q p := by rw [q_eq_norm_sq];positivity
theorem q_continuous : Continuous q := by
  have h : q = fun p => ‖F p‖^2 := funext q_eq_norm_sq
  rw [h]; exact F.continuous_of_finiteDimensional.norm.pow 2
theorem E_measurable (c : ℝ) : MeasurableSet (E c) :=
  measurableSet_le q_continuous.measurable measurable_const

theorem E_eq_preimage {c : ℝ} (hc : 0≤c) :
    E c = F ⁻¹' Metric.closedBall (0:Plane) (Real.sqrt c) := by
  apply Set.ext; intro x
  simp only [E,Set.mem_setOf_eq,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right,q_eq_norm_sq]
  exact (Real.le_sqrt (norm_nonneg _) hc).symm

theorem area_nonnegative (c : ℝ) (hc : 0≤c) :
    volume (E c) = ENNReal.ofReal (Real.pi*c/Real.sqrt 6) := by
  have hF : LinearMap.det F ≠ 0 := by rw [determinant];positivity
  rw [E_eq_preimage hc,Measure.addHaar_preimage_linearMap volume hF,determinant,
    EuclideanSpace.volume_closedBall_fin_two,abs_of_pos (by positivity)]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc,
      ← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (by positivity)]
  congr 1;ring

theorem area (c : ℝ) (hc : 0<c) :
    volume (E c) = ENNReal.ofReal (Real.pi*c/Real.sqrt 6) :=
  area_nonnegative c hc.le

theorem band_area {a b : ℝ} (ha : 0<a) (hab : a<b) :
    volume {p : Plane | a<q p ∧ q p≤b} = ENNReal.ofReal (Real.pi*(b-a)/Real.sqrt 6) := by
  have he : {p : Plane | a<q p ∧ q p≤b} = E b \ E a := by
    ext x; simp [E,and_comm]
  have hsub : E a ⊆ E b := fun _ hx => le_trans hx hab.le
  have hfin : volume (E a) ≠ ∞ := by rw [area a ha];exact ENNReal.ofReal_ne_top
  rw [he,measure_diff (μ:=(volume : Measure Plane)) hsub (E_measurable a).nullMeasurableSet hfin,area _ (ha.trans hab),area _ ha,
      ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1;ring

theorem level_null (c : ℝ) : volume {p : Plane | q p=c}=0 := by
  by_cases hc : 0≤c
  · have he : {p : Plane | q p=c} = F ⁻¹' Metric.sphere (0:Plane) (Real.sqrt c) := by
      ext x
      change q x=c ↔ dist (F x) 0=Real.sqrt c
      rw [dist_zero_right,q_eq_norm_sq]
      constructor <;> intro h <;> nlinarith [norm_nonneg (F x),Real.sqrt_nonneg c,Real.sq_sqrt hc]
    rw [he,Measure.addHaar_preimage_linearMap volume (by rw [determinant];positivity),
        Measure.addHaar_sphere, mul_zero]
  · have he : {p : Plane | q p=c} = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      exact hc (show 0 ≤ c by rw [← (show q x = c from hx)];exact q_nonneg x)
    rw [he,measure_empty]
end
end SpectralExample.Example52
#print axioms SpectralExample.Example52.coords
#print axioms SpectralExample.Example52.determinant
#print axioms SpectralExample.Example52.q_eq_norm_sq
#print axioms SpectralExample.Example52.q_nonneg
#print axioms SpectralExample.Example52.q_continuous
#print axioms SpectralExample.Example52.E_measurable
#print axioms SpectralExample.Example52.E_eq_preimage
#print axioms SpectralExample.Example52.area_nonnegative
#print axioms SpectralExample.Example52.area
#print axioms SpectralExample.Example52.band_area
#print axioms SpectralExample.Example52.level_null
