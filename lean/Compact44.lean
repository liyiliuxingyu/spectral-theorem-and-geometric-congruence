import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! 例 4.4 的有限秩步：两个标量泛函各乘一个固定向量，其和的像落在这两向量
张成的平面中。这里允许两向量相关或为零，因此秩结论是“不超过二”。 -/
namespace SpectralExample.Compact44
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pair_range (a b : E →L[ℝ] ℝ) (u v : E) :
    LinearMap.range (a.smulRight u + b.smulRight v).toLinearMap ≤
      Submodule.span ℝ ({u,v} : Set E) := by
  rintro _ ⟨x,rfl⟩
  change a x • u + b x • v ∈ _
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem pair_finite_rank (a b : E →L[ℝ] ℝ) (u v : E) :
    FiniteDimensional ℝ (LinearMap.range (a.smulRight u + b.smulRight v).toLinearMap) := by
  classical
  letI : FiniteDimensional ℝ (Submodule.span ℝ ({u,v} : Set E)) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton v).insert u)
  exact Submodule.finiteDimensional_of_le (pair_range a b u v)

theorem pair_rank_le_two (a b : E →L[ℝ] ℝ) (u v : E) :
    Module.finrank ℝ (LinearMap.range (a.smulRight u + b.smulRight v).toLinearMap) ≤ 2 := by
  classical
  letI : FiniteDimensional ℝ (Submodule.span ℝ ({u,v} : Set E)) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton v).insert u)
  apply (Submodule.finrank_mono (pair_range a b u v)).trans
  apply (finrank_span_le_card (R:=ℝ) ({u,v} : Set E)).trans
  by_cases h : u = v
  · subst v; simp
  · simp [h]

theorem compact_pair (a b : E →L[ℝ] ℝ) (u v : E) :
    IsCompactOperator (a.smulRight u + b.smulRight v) := by
  let F := a.smulRight u + b.smulRight v
  let V := LinearMap.range F.toLinearMap
  letI : FiniteDimensional ℝ V := pair_finite_rank a b u v
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    F.toLinearMap (by norm_num : (0:ℝ)<1)).mpr
  refine ⟨Subtype.val '' (Metric.closedBall (0:V) ‖F‖),
    (isCompact_closedBall (0:V) ‖F‖).image continuous_subtype_val,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟨F x,⟨x,rfl⟩⟩,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  change ‖F x‖ ≤ ‖F‖
  simpa only [mul_one] using (F.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg F))

end
end SpectralExample.Compact44
#print axioms SpectralExample.Compact44.pair_range
#print axioms SpectralExample.Compact44.pair_finite_rank
#print axioms SpectralExample.Compact44.pair_rank_le_two
#print axioms SpectralExample.Compact44.compact_pair
