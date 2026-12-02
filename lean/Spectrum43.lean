import Diag43
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! 例 4.3：在复 Hilbert 空间 ℓ² 的有界算子代数中直接求谱。
书中从 1 起编号，故下标 n 对应书中的 n+1。 -/
namespace SpectralExample.Spectrum43
open SpectralExample.Diag43 Filter Topology
noncomputable section

def eigenvalueAt (n : ℕ) : ℂ := weight n

theorem weights_tendsto_zero : Tendsto eigenvalueAt atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0)
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)

def basisVector (n : ℕ) : H := lp.single 2 n (1 : ℂ)

theorem basis_norm (n : ℕ) : ‖basisVector n‖ = 1 := by
  simp [basisVector,lp.norm_single (by norm_num : (0:ENNReal)<2)]

theorem basis_eigenvector (n : ℕ) :
    Module.End.HasEigenvector T.toLinearMap (eigenvalueAt n) (basisVector n) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    apply lp.ext; funext j
    change T (basisVector n) j = (eigenvalueAt n) * (basisVector n j)
    rw [T_apply]
    by_cases hj : j = n
    · subst j; rfl
    · have hzero : basisVector n j = 0 := lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) hj
      rw [hzero,mul_zero,mul_zero]
  · intro hz
    have h := basis_norm n
    rw [hz,norm_zero] at h
    exact zero_ne_one h

/-- 从任一非零坐标读出本征值，不假设全部谱都是点谱。 -/
theorem eigenvalue_iff (z : ℂ) : Module.End.HasEigenvalue T.toLinearMap z ↔ z ∈ Set.range eigenvalueAt := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have hn : ∃ n : ℕ, v n ≠ 0 := by
      by_contra! hzero
      exact hv.2 (lp.ext (funext hzero))
    obtain ⟨n,hn⟩ := hn
    refine ⟨n,?_⟩
    have he := congrArg (fun x : H => x n) hv.apply_eq_smul
    change (eigenvalueAt n)*(v n) = z*(v n) at he
    exact mul_right_cancel₀ hn he
  · rintro ⟨n,rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (basis_eigenvector n)

theorem zero_not_eigenvalue : ¬ Module.End.HasEigenvalue T.toLinearMap 0 := by
  rw [eigenvalue_iff]
  rintro ⟨n,hn⟩
  exact (Complex.ofReal_ne_zero.mpr (weight_pos n).ne') hn

theorem weights_in_spectrum (n : ℕ) : eigenvalueAt n ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  intro hunit
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  have hx := (basis_eigenvector n).apply_eq_smul
  have hzero : (algebraMap ℂ (H →L[ℂ] H) (eigenvalueAt n)-T) (basisVector n) = 0 := by
    change eigenvalueAt n • basisVector n - T (basisVector n) = 0
    exact sub_eq_zero.mpr hx.symm
  exact (basis_eigenvector n).2 (hi (hzero.trans (map_zero _).symm))

/-- 若有有界逆，单位向量给出 1 ≤ ‖T⁻¹‖/(n+1)，与右端趋零矛盾。 -/
theorem zero_in_spectrum : (0 : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.zero_mem_iff]
  rintro ⟨u,hu⟩
  let V : H →L[ℂ] H := ↑u⁻¹
  have hleft (x : H) : V (T x) = x := by
    rw [← hu]
    exact congrArg (fun A : H →L[ℂ] H => A x) u.inv_mul
  have hbound (n : ℕ) : 1 ≤ ‖V‖*‖eigenvalueAt n‖ := by
    have h := V.le_opNorm (T (basisVector n))
    rw [hleft,basis_norm] at h
    have he : T (basisVector n) = eigenvalueAt n • basisVector n := (basis_eigenvector n).apply_eq_smul
    rwa [he,norm_smul,basis_norm,mul_one] at h
  have hlim : Tendsto (fun n => ‖V‖ * ‖eigenvalueAt n‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul weights_tendsto_zero.norm :
      Tendsto (fun n => ‖V‖ * ‖eigenvalueAt n‖) atTop (𝓝 (‖V‖ * ‖(0:ℂ)‖)))
  exact (not_le_of_gt zero_lt_one) (ge_of_tendsto hlim (Eventually.of_forall hbound))

/-- z≠0 时逆对角元收敛于 1/z，因此其模一致有界。 -/
theorem inv_weights_bounded (z : ℂ) (hz : z≠0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(z-eigenvalueAt n)⁻¹‖ ≤ C := by
  have ht : Tendsto (fun n => (z-eigenvalueAt n)⁻¹) atTop (𝓝 z⁻¹) := by
    have hsub : Tendsto (fun n => z-eigenvalueAt n) atTop (𝓝 z) := by
      simpa using weights_tendsto_zero.const_sub z
    exact hsub.inv₀ hz
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  have hc (n : ℕ) := hC _ ⟨n,rfl⟩
  exact ⟨C,(norm_nonneg _).trans (hc 0),hc⟩

theorem resolvent_inverse (z : ℂ) (hz : z ≠ 0) (hout : z ∉ Set.range eigenvalueAt) :
    ∃ B : H →L[ℂ] H, (∀ x n, B x n = (z-eigenvalueAt n)⁻¹*x n) ∧
      (algebraMap ℂ (H →L[ℂ] H) z-T)*B = 1 ∧ B*(algebraMap ℂ (H →L[ℂ] H) z-T) = 1 := by
  obtain ⟨C,hC,hb⟩ := inv_weights_bounded z hz
  let B := multiplier (fun n => (z-eigenvalueAt n)⁻¹) C hC hb
  have hs (n : ℕ) : z-eigenvalueAt n ≠ 0 := sub_ne_zero.mpr (fun e => hout ⟨n,e.symm⟩)
  refine ⟨B, fun _ _ => rfl, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    change z*((z-eigenvalueAt n)⁻¹*x n)-(eigenvalueAt n)*((z-eigenvalueAt n)⁻¹*x n) = x n
    rw [← sub_mul,← mul_assoc,mul_inv_cancel₀ (hs n),one_mul]
  · apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    change (z-eigenvalueAt n)⁻¹*(z*x n-(eigenvalueAt n)*x n) = x n
    rw [← sub_mul,← mul_assoc,inv_mul_cancel₀ (hs n),one_mul]

theorem spectrum_exact : spectrum ℂ T = insert (0 : ℂ) (Set.range eigenvalueAt) := by
  ext z
  constructor
  · intro h
    by_contra hnot
    simp only [Set.mem_insert_iff,not_or] at hnot
    obtain ⟨B,_,hL,hR⟩ := resolvent_inverse z hnot.1 hnot.2
    exact (spectrum.mem_iff.mp h) ⟨⟨_,B,hL,hR⟩,rfl⟩
  · rintro (rfl | ⟨n,rfl⟩)
    · exact zero_in_spectrum
    · exact weights_in_spectrum n

end
end SpectralExample.Spectrum43
#print axioms SpectralExample.Spectrum43.weights_tendsto_zero
#print axioms SpectralExample.Spectrum43.basis_norm
#print axioms SpectralExample.Spectrum43.basis_eigenvector
#print axioms SpectralExample.Spectrum43.eigenvalue_iff
#print axioms SpectralExample.Spectrum43.zero_not_eigenvalue
#print axioms SpectralExample.Spectrum43.weights_in_spectrum
#print axioms SpectralExample.Spectrum43.zero_in_spectrum
#print axioms SpectralExample.Spectrum43.inv_weights_bounded
#print axioms SpectralExample.Spectrum43.resolvent_inverse
#print axioms SpectralExample.Spectrum43.spectrum_exact
