import Quadratic46
import Compact43
import Mathlib.Tactic.FieldSimp

/-! 例 4.6：单位等值集无界；平移后最小半径达到，而上确界只被逼近。 -/
namespace SpectralExample.Example46
open SpectralExample.Diag43 SpectralExample.Quadratic46 Filter
open scoped Topology InnerProductSpace
noncomputable section

def rad (b : ℝ) : ℝ := 1 / Real.sqrt b
theorem rad_pos {b : ℝ} (hb : 0<b) : 0 < rad b := by unfold rad; positivity
theorem rad_sq {b : ℝ} (hb : 0<b) : rad b ^ 2 = 1/b := by
  rw [rad,div_pow,Real.sq_sqrt hb.le,one_pow]

def level (ε : ℝ) : Set H := {x | energy x + ε * ‖x‖^2 = 1}
/-- 与原题在复 Hilbert 空间中的等值方程完全等价。 -/
theorem level_iff_complex (ε : ℝ) (x : H) :
    x ∈ level ε ↔ inner (𝕜:=ℂ) ((T+(ε:ℂ) • (1:H →L[ℂ] H)) x) x = 1 := by
  change energy x + ε*‖x‖^2=1 ↔ _
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_left, inner_smul_left,
    inner_eq_real_energy, inner_self_eq_norm_sq_to_K]
  simp only [Complex.conj_ofReal]
  constructor
  · intro h
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one] using
      congrArg ((↑) : ℝ → ℂ) h
  · intro h
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one] using h
def radii (ε : ℝ) : Set ℝ := (fun x : H => ‖x‖) '' level ε

def point (ε : ℝ) (n : ℕ) : H := lp.single 2 n ((rad (ε+weight n):ℝ):ℂ)

theorem point_norm {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : ‖point ε n‖ = rad (ε+weight n) := by
  rw [point,lp.norm_single (by norm_num : 0<(2:ENNReal)),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rad_pos (add_pos_of_nonneg_of_pos hε (weight_pos n)))]

theorem point_mem {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : point ε n ∈ level ε := by
  have hp : 0 < ε+weight n := add_pos_of_nonneg_of_pos hε (weight_pos n)
  change energy (point ε n) + ε*‖point ε n‖^2=1
  rw [point_norm hε,point,energy_single,rad_sq hp]
  field_simp [hp.ne'];ring

theorem rad_mem {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : rad (ε+weight n) ∈ radii ε :=
  ⟨point ε n,point_mem hε n,point_norm hε n⟩

theorem unbounded : ¬ Bornology.IsBounded (level 0) := by
  rintro h
  obtain ⟨C,hC⟩ := h.exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_gt (C^2)
  have hz := hC (point 0 n) (point_mem (le_refl 0) n)
  have hp := rad_pos (weight_pos n)
  rw [point_norm (le_refl 0), zero_add] at hz
  have hsq : rad (weight n)^2 ≤ C^2 := by
    exact pow_le_pow_left₀ hp.le hz 2
  rw [rad_sq (weight_pos n),weight,one_div_one_div] at hsq
  linarith

theorem radius_bounds {ε : ℝ} (he : 0<ε) {x : H} (hx : x ∈ level ε) :
    rad (ε+1) ≤ ‖x‖ ∧ ‖x‖ < rad ε := by
  change energy x+ε*‖x‖^2=1 at hx
  have hn : x ≠ 0 := by
    rintro rfl
    simp [energy] at hx
  have hp := energy_pos x hn
  have hu := energy_le_norm_sq x
  have ha : 0 < ε+1 := by linarith
  constructor
  · have hh : rad (ε+1)^2 ≤ ‖x‖^2 := by
      rw [rad_sq ha]; apply (div_le_iff₀ ha).mpr; nlinarith
    exact (sq_le_sq₀ (rad_pos ha).le (norm_nonneg x)).mp hh
  · have hh : ‖x‖^2 < rad ε^2 := by
      rw [rad_sq he]; apply (lt_div_iff₀ he).mpr; nlinarith
    exact (sq_lt_sq₀ (norm_nonneg x) (rad_pos he).le).mp hh

theorem minimum {ε : ℝ} (he : 0<ε) : IsLeast (radii ε) (rad (ε+1)) := by
  constructor
  · simpa [weight] using rad_mem he.le 0
  · rintro _ ⟨x,hx,rfl⟩; exact (radius_bounds he hx).1

theorem approaching {ε : ℝ} (he : 0<ε) :
    Tendsto (fun n => rad (ε+weight n)) atTop (𝓝 (rad ε)) := by
  have h : Tendsto (fun n => ε+weight n) atTop (𝓝 ε) := by
    simpa using (tendsto_const_nhds (x:=ε)).add Compact43.weight_tendsto_zero
  exact tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp h)
    (Real.sqrt_pos.mpr he).ne'

theorem supremum {ε : ℝ} (he : 0<ε) : IsLUB (radii ε) (rad ε) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩; exact (radius_bounds he hx).2.le
  · intro c hc
    exact le_of_tendsto' (approaching he) (fun n => hc (rad_mem he.le n))

theorem supremum_not_attained {ε : ℝ} (he : 0<ε) : rad ε ∉ radii ε := by
  rintro ⟨x,hx,eq⟩
  exact (radius_bounds he hx).2.ne eq

end
end SpectralExample.Example46
#print axioms SpectralExample.Example46.rad_pos
#print axioms SpectralExample.Example46.rad_sq
#print axioms SpectralExample.Example46.point_norm
#print axioms SpectralExample.Example46.point_mem
#print axioms SpectralExample.Example46.rad_mem
#print axioms SpectralExample.Example46.unbounded
#print axioms SpectralExample.Example46.radius_bounds
#print axioms SpectralExample.Example46.minimum
#print axioms SpectralExample.Example46.approaching
#print axioms SpectralExample.Example46.supremum
#print axioms SpectralExample.Example46.supremum_not_attained
#print axioms SpectralExample.Example46.level_iff_complex
