import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

/-! 例 4.2：Hilbert 空间中正交投影的几何。 -/
namespace SpectralExample.ProjectionGeometry
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (V : Submodule ℝ E) [V.HasOrthogonalProjection]

def P : E →L[ℝ] E := V.subtypeL.comp V.orthogonalProjection

theorem fixed_iff (x : E) : P V x = x ↔ x ∈ V :=
  Submodule.orthogonalProjection_eq_self_iff

theorem killed_iff (x : E) : P V x = 0 ↔ x ∈ Vᗮ := by
  change (V.orthogonalProjection x : E) = 0 ↔ x ∈ Vᗮ
  rw [← Submodule.orthogonalProjection_eq_zero_iff]
  exact ⟨fun h => Subtype.ext h,fun h => by rw [h]; rfl⟩

theorem idempotent (x : E) : P V (P V x) = P V x :=
  (fixed_iff V _).mpr (V.orthogonalProjection x).property

theorem self_adjoint_inner (x y : E) :
    inner (𝕜 := ℝ) (P V x) y = inner (𝕜 := ℝ) x (P V y) :=
  Submodule.inner_orthogonalProjection_left_eq_right V x y

theorem projected_of_split {f u r : E} (hu : u ∈ V) (hr : r ∈ Vᗮ) (hf : f = u+r) :
    P V f = u := Submodule.eq_orthogonalProjection_of_mem_orthogonal' hu hr hf

theorem orthogonal_error (x : E) : x - P V x ∈ Vᗮ :=
  Submodule.sub_orthogonalProjection_mem_orthogonal x

theorem pythagoras (x v : E) (hv : v ∈ V) :
    ‖x-v‖^2 = ‖x-P V x‖^2 + ‖P V x-v‖^2 := by
  have hp : P V x - v ∈ V := V.sub_mem (V.orthogonalProjection x).property hv
  have ho := Submodule.orthogonalProjection_inner_eq_zero x (P V x-v) hp
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x-P V x) (P V x-v) ho
  simpa only [sub_add_sub_cancel, pow_two] using h

theorem unique_nearest (x v : E) (hv : v ∈ V) :
    ‖x-P V x‖ ≤ ‖x-v‖ ∧ (‖x-v‖ = ‖x-P V x‖ ↔ v=P V x) := by
  have h := pythagoras V x v hv
  constructor
  · nlinarith [norm_nonneg (x-v), norm_nonneg (x-P V x), sq_nonneg ‖P V x-v‖]
  · constructor
    · intro he
      have hn : ‖P V x-v‖ = 0 := by rw [he] at h; nlinarith [norm_nonneg (P V x-v)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
    · rintro rfl; rfl

end
end SpectralExample.ProjectionGeometry
#print axioms SpectralExample.ProjectionGeometry.fixed_iff
#print axioms SpectralExample.ProjectionGeometry.killed_iff
#print axioms SpectralExample.ProjectionGeometry.idempotent
#print axioms SpectralExample.ProjectionGeometry.self_adjoint_inner
#print axioms SpectralExample.ProjectionGeometry.projected_of_split
#print axioms SpectralExample.ProjectionGeometry.orthogonal_error
#print axioms SpectralExample.ProjectionGeometry.pythagoras
#print axioms SpectralExample.ProjectionGeometry.unique_nearest
