import Diag43

/-! 例 4.6：复 Hilbert 空间的二次型及其真实级数、严格正性和坐标轴端点。 -/
namespace SpectralExample.Quadratic46
open SpectralExample.Diag43
open scoped InnerProductSpace
noncomputable section

def energy (x : H) : ℝ := (inner (𝕜:=ℂ) (T x) x).re

private theorem coord_inner (x : H) (n : ℕ) :
    inner (𝕜:=ℂ) (T x n) (x n) = (↑(weight n * ‖x n‖^2) : ℂ) := by
  rw [T_apply]
  change inner (𝕜:=ℂ) ((weight n : ℂ) • x n) (x n) = _
  rw [inner_smul_left,inner_self_eq_norm_sq_to_K]
  simp

theorem weighted_hasSum (x : H) : HasSum (fun n => weight n * ‖x n‖^2) (energy x) := by
  have h := Complex.hasSum_re (lp.hasSum_inner (𝕜:=ℂ) (T x) x)
  simpa only [coord_inner,Complex.ofReal_re,energy] using h

theorem energy_eq_tsum (x : H) : energy x = ∑' n, weight n * ‖x n‖^2 :=
  (weighted_hasSum x).tsum_eq.symm

theorem inner_eq_real_energy (x : H) : inner (𝕜:=ℂ) (T x) x = (energy x : ℂ) := by
  apply Complex.ext
  · rfl
  · have h := Complex.hasSum_im (lp.hasSum_inner (𝕜:=ℂ) (T x) x)
    simp only [coord_inner,Complex.ofReal_im] at h
    simpa using h.tsum_eq.symm

theorem energy_pos (x : H) (hx : x≠0) : 0<energy x := by
  obtain ⟨n,hn⟩ : ∃ n, x n ≠ 0 := by
    by_contra! h
    exact hx (lp.ext (funext h))
  rw [energy_eq_tsum]
  exact (weighted_hasSum x).summable.tsum_pos
    (fun j => mul_nonneg (weight_pos j).le (sq_nonneg _)) n
    (mul_pos (weight_pos n) (sq_pos_of_pos (norm_pos_iff.mpr hn)))

theorem energy_le_norm_sq (x : H) : energy x ≤ ‖x‖^2 := by
  have hT : ‖T‖ ≤ 1 := multiplier_norm_le _ _ _ _
  have hx : ‖T x‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖T‖*‖x‖ := T.le_opNorm x
      _ ≤ 1*‖x‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = _ := one_mul _
  calc
    _ ≤ ‖inner (𝕜:=ℂ) (T x) x‖ := Complex.re_le_norm _
    _ ≤ ‖T x‖*‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*‖x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = _ := (sq _).symm

theorem energy_single (n : ℕ) (t : ℝ) :
    energy (lp.single 2 n (t:ℂ) : H) = weight n*t^2 := by
  rw [energy,lp.inner_single_right]
  have h := congrArg Complex.re (coord_inner (lp.single 2 n (t:ℂ) : H) n)
  simpa only [lp.single_apply_self,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

theorem norm_single_real (n : ℕ) (t : ℝ) :
    ‖(lp.single 2 n (t:ℂ):H)‖ = |t| := by
  rw [lp.norm_single (by norm_num : 0<(2:ENNReal)),Complex.norm_real,Real.norm_eq_abs]

end
end SpectralExample.Quadratic46

#print axioms SpectralExample.Quadratic46.weighted_hasSum
#print axioms SpectralExample.Quadratic46.energy_eq_tsum
#print axioms SpectralExample.Quadratic46.inner_eq_real_energy
#print axioms SpectralExample.Quadratic46.energy_pos
#print axioms SpectralExample.Quadratic46.energy_le_norm_sq
#print axioms SpectralExample.Quadratic46.energy_single
#print axioms SpectralExample.Quadratic46.norm_single_real
