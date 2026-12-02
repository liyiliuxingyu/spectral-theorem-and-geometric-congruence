import ProjectionGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! 周期区间上真正的实 L²；使用归一化的勒贝格测度。端点是零测集。 -/
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace SpectralExample.FourierL2
noncomputable section
def baseMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) (2*Real.pi))
def μ : Measure ℝ := ENNReal.ofReal (1/(2*Real.pi)) • baseMeasure
instance : IsFiniteMeasure baseMeasure := by unfold baseMeasure; infer_instance
instance : IsFiniteMeasure μ := Measure.smul_finite baseMeasure ENNReal.ofReal_ne_top
abbrev Space := Lp ℝ 2 μ

theorem inner_of_reps (x y : Space) (f g : ℝ → ℝ) (hf : ⇑x =ᵐ[μ] f) (hg : ⇑y =ᵐ[μ] g) :
    inner (𝕜:=ℝ) x y =
    (1/(2*Real.pi)) * ∫ t in (0:ℝ)..2*Real.pi, f t * g t := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ t, f t * g t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf,hg] with t ht hu
      rw [ht,hu]; exact mul_comm _ _
    _ = _ := by
      rw [μ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), intervalIntegral.integral_of_le (by positivity)]
      rfl

def hOne : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const 1
def hCos : MemLp Real.cos 2 μ :=
  MemLp.of_bound Real.continuous_cos.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using abs_le.mpr ⟨Real.neg_one_le_cos x,Real.cos_le_one x⟩))
def hSin : MemLp Real.sin 2 μ :=
  MemLp.of_bound Real.continuous_sin.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using abs_le.mpr ⟨Real.neg_one_le_sin x,Real.sin_le_one x⟩))
def hSin2 : MemLp (fun t : ℝ => Real.sin (2*t)) 2 μ :=
  MemLp.of_bound (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using abs_le.mpr ⟨Real.neg_one_le_sin (2*x),Real.sin_le_one (2*x)⟩))

def e : Space := hOne.toLp _
def c : Space := hCos.toLp _
def s : Space := hSin.toLp _
def r : Space := hSin2.toLp _
def generators : Set Space := {e,c,s}
def V : Submodule ℝ Space := Submodule.span ℝ generators
instance : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
  ((Set.finite_singleton s).insert c |>.insert e)


def kept : Space := (3:ℝ) • e + (2:ℝ) • c
def signal : Space := kept+r
theorem kept_mem : kept ∈ V := by
  apply V.add_mem
  · apply V.smul_mem; apply Submodule.subset_span; simp [generators]
  · apply V.smul_mem; apply Submodule.subset_span; simp [generators]

theorem residual_orthogonal (he : inner (𝕜:=ℝ) e r = 0) (hc : inner (𝕜:=ℝ) c r = 0)
    (hs : inner (𝕜:=ℝ) s r = 0) : r ∈ Vᗮ := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    simp only [generators,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl
    · exact he
    · exact hc
    · exact hs
  | zero => simp
  | add u v _ _ hu hv => simp [inner_add_left,hu,hv]
  | smul a u _ hu => simp [inner_smul_left,hu]

theorem kept_ae : ⇑kept =ᵐ[μ] (fun t => 3+2*Real.cos t) := by
  filter_upwards [Lp.coeFn_add ((3:ℝ) • e) ((2:ℝ) • c),Lp.coeFn_smul (3:ℝ) e,
    Lp.coeFn_smul (2:ℝ) c,hOne.coeFn_toLp,hCos.coeFn_toLp] with t ht ha hb he hc
  change ((3:ℝ) • e + (2:ℝ) • c : Space) t = _
  change ((3:ℝ) • e + (2:ℝ) • c : Space) t = ((3:ℝ) • e : Space) t + ((2:ℝ) • c : Space) t at ht
  change ((3:ℝ) • e : Space) t = 3*e t at ha
  change ((2:ℝ) • c : Space) t = 2*c t at hb
  change e t = 1 at he
  change c t = Real.cos t at hc
  rw [ht,ha,hb,he,hc];ring

theorem signal_ae : ⇑signal =ᵐ[μ] (fun t => 3+2*Real.cos t+Real.sin (2*t)) := by
  filter_upwards [Lp.coeFn_add kept r,kept_ae,hSin2.coeFn_toLp] with t ht hk hr
  change (kept+r) t = _
  change (kept+r) t = kept t+r t at ht
  change r t = Real.sin (2*t) at hr
  rw [ht,hk,hr]

end
end SpectralExample.FourierL2
#print axioms SpectralExample.FourierL2.inner_of_reps
#print axioms SpectralExample.FourierL2.kept_mem
#print axioms SpectralExample.FourierL2.residual_orthogonal
#print axioms SpectralExample.FourierL2.kept_ae
#print axioms SpectralExample.FourierL2.signal_ae
