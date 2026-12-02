import FourierL2
import Example42

/-! 例 4.2：把归一化的区间积分接到 L² 等价类上的正交投影。 -/
open MeasureTheory
open scoped InnerProductSpace
namespace SpectralExample.FourierL2
noncomputable section

theorem residual_mem_orthogonal : r ∈ Vᗮ := by
  apply residual_orthogonal
  · rw [inner_of_reps e r _ _ hOne.coeFn_toLp hSin2.coeFn_toLp]
    simp only [one_mul]
    change _ * (∫ t in (0:ℝ)..2*Real.pi, Example42.residual t) = 0
    rw [Example42.integral_residual, mul_zero]
  · rw [inner_of_reps c r _ _ hCos.coeFn_toLp hSin2.coeFn_toLp]
    change _ * (∫ t in (0:ℝ)..2*Real.pi, Real.cos t * Example42.residual t) = 0
    rw [Example42.integral_cos_residual,mul_zero]
  · rw [inner_of_reps s r _ _ hSin.coeFn_toLp hSin2.coeFn_toLp]
    change _ * (∫ t in (0:ℝ)..2*Real.pi, Real.sin t * Example42.residual t) = 0
    rw [Example42.integral_sin_residual,mul_zero]

theorem actual_projection : ProjectionGeometry.P V signal = kept :=
  ProjectionGeometry.projected_of_split V kept_mem residual_mem_orthogonal rfl

theorem residual_of_projection : signal - ProjectionGeometry.P V signal = r := by
  rw [actual_projection]; simp [signal]

theorem residual_norm_sq : ‖r‖ ^ 2 = 1/2 := by
  rw [← real_inner_self_eq_norm_sq,inner_of_reps r r _ _ hSin2.coeFn_toLp hSin2.coeFn_toLp]
  exact Example42.inner_residual_residual

theorem kept_norm_sq : ‖kept‖ ^ 2 = 11 := by
  rw [← real_inner_self_eq_norm_sq,inner_of_reps kept kept _ _ kept_ae kept_ae]
  exact Example42.inner_pf_pf

theorem comparison (v : Space) (hv : v ∈ V) : ‖signal-v‖^2 = 1/2 + ‖kept-v‖^2 := by
  have h := ProjectionGeometry.pythagoras V signal v hv
  rw [residual_of_projection, actual_projection, residual_norm_sq] at h
  exact h

theorem unique_best (v : Space) (hv : v ∈ V) :
    ‖signal-kept‖ ≤ ‖signal-v‖ ∧ (‖signal-v‖ = ‖signal-kept‖ ↔ v=kept) := by
  simpa only [actual_projection] using ProjectionGeometry.unique_nearest V signal v hv

theorem signal_norm_sq : ‖signal‖^2 = 23/2 := by
  have h := comparison 0 V.zero_mem
  rw [sub_zero, sub_zero,kept_norm_sq] at h
  linarith

/-- 两个本征子空间按具体 L² 向量的方程刻画；两者都含非零向量。 -/
theorem eigenspaces (v : Space) :
    (ProjectionGeometry.P V v = v ↔ v ∈ V) ∧ (ProjectionGeometry.P V v = 0 ↔ v ∈ Vᗮ) :=
  ⟨ProjectionGeometry.fixed_iff V v, ProjectionGeometry.killed_iff V v⟩

theorem eigen_witnesses :
    (kept ≠ 0 ∧ ProjectionGeometry.P V kept = kept) ∧
    (r ≠ 0 ∧ ProjectionGeometry.P V r = 0) := by
  have hk : kept ≠ 0 := by
    intro hz
    have h := kept_norm_sq
    rw [hz,norm_zero] at h
    norm_num at h
  have hr : r ≠ 0 := by
    intro hz
    have h := residual_norm_sq
    rw [hz,norm_zero] at h
    norm_num at h
  exact ⟨⟨hk,(eigenspaces kept).1.mpr kept_mem⟩,⟨hr,(eigenspaces r).2.mpr residual_mem_orthogonal⟩⟩

theorem not_isometry : ¬ Isometry (ProjectionGeometry.P V) := by
  intro hi
  exact eigen_witnesses.2.1 (hi.injective (by rw [eigen_witnesses.2.2,map_zero]))

end
end SpectralExample.FourierL2
#print axioms SpectralExample.FourierL2.residual_mem_orthogonal
#print axioms SpectralExample.FourierL2.actual_projection
#print axioms SpectralExample.FourierL2.residual_of_projection
#print axioms SpectralExample.FourierL2.residual_norm_sq
#print axioms SpectralExample.FourierL2.kept_norm_sq
#print axioms SpectralExample.FourierL2.comparison
#print axioms SpectralExample.FourierL2.unique_best
#print axioms SpectralExample.FourierL2.signal_norm_sq
#print axioms SpectralExample.FourierL2.not_isometry
#print axioms SpectralExample.FourierL2.eigenspaces
#print axioms SpectralExample.FourierL2.eigen_witnesses
