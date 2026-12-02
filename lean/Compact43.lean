import Diag43
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! 例 4.3：用截断后的前 N 个坐标证明有限秩，再在算子范数拓扑中取极限。 -/
namespace SpectralExample.Compact43
open SpectralExample.Diag43 Filter
open scoped Topology
noncomputable section

private def headMap (N : ℕ) : H →ₗ[ℂ] (Fin N → ℂ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finite_rank_trunc (N : ℕ) : FiniteDimensional ℂ (LinearMap.range (trunc N).toLinearMap) := by
  let V := LinearMap.range (trunc N).toLinearMap
  apply FiniteDimensional.of_injective ((headMap N).comp V.subtype)
  intro x y hxy
  apply Subtype.ext
  apply lp.ext
  funext n
  by_cases hn : n<N
  · exact congrFun hxy ⟨n,hn⟩
  · obtain ⟨u,hu⟩ := x.property
    obtain ⟨w,hw⟩ := y.property
    change (trunc N) u = x.val at hu
    change (trunc N) w = y.val at hw
    change x.val n = y.val n
    rw [← hu,← hw,trunc_apply,trunc_apply,if_neg hn,if_neg hn]

/-- 有限维值域中包含单位球的像的闭球紧；将它包含回原空间。 -/
theorem compact_of_finite_range {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (A : X →L[𝕜] Y)
    (h : FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap)) : IsCompactOperator A := by
  let V := LinearMap.range A.toLinearMap
  letI : FiniteDimensional 𝕜 V := h
  letI : ProperSpace V := FiniteDimensional.proper 𝕜 V
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    A.toLinearMap (by norm_num : (0:ℝ)<1)).mpr
  refine ⟨Subtype.val '' (Metric.closedBall (0:V) ‖A‖),
    (isCompact_closedBall (0:V) ‖A‖).image continuous_subtype_val, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟨A x, ⟨x,rfl⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  change ‖A x‖ ≤ ‖A‖
  calc
    _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = _ := mul_one _

theorem trunc_compact (N : ℕ) : IsCompactOperator (trunc N) :=
  compact_of_finite_range (trunc N) (finite_rank_trunc N)

theorem weight_tendsto_zero : Tendsto weight atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem trunc_tendsto : Tendsto trunc atTop (𝓝 T) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [norm_sub_rev (trunc _) T,norm_sub_trunc] using weight_tendsto_zero

theorem T_compact : IsCompactOperator T :=
  isCompactOperator_of_tendsto trunc_tendsto (Eventually.of_forall trunc_compact)

end
end SpectralExample.Compact43

#print axioms SpectralExample.Compact43.finite_rank_trunc
#print axioms SpectralExample.Compact43.compact_of_finite_range
#print axioms SpectralExample.Compact43.trunc_compact
#print axioms SpectralExample.Compact43.weight_tendsto_zero
#print axioms SpectralExample.Compact43.trunc_tendsto
#print axioms SpectralExample.Compact43.T_compact
