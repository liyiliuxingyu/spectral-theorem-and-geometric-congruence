import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! 例 6.1：复数乘法给出实矩阵 Q；辐角、模长、实际点像和全平面等距。 -/
namespace SpectralExample.Example61
open Complex
noncomputable section
def k : ℝ := (Real.sqrt 5)⁻¹
def a : ℂ := (2+I)*(k:ℂ)
def rotate (z : ℂ) := a*z

theorem coordinates (z : ℂ) :
    (rotate z).re = (2*z.re - z.im)/Real.sqrt 5 ∧
    (rotate z).im = (z.re + 2*z.im)/Real.sqrt 5 := by
  simp only [rotate,a,k,div_eq_mul_inv]
  generalize (Real.sqrt 5)⁻¹ = r
  constructor <;> simp [mul_re,mul_im] <;> ring

theorem a_norm : ‖a‖=1 := by
  have hbase : ‖(2+I : ℂ)‖=Real.sqrt 5 := by
    rw [Complex.norm_def,Complex.normSq_apply];norm_num
  rw [a,norm_mul,hbase,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold k;positivity)]
  exact mul_inv_cancel₀ (by positivity)

theorem angle : a.arg = Real.arctan (1/2) := by
  rw [a,arg_mul_real (by unfold k; positivity)]
  have he : (0:ℝ)<(2+I).re := by norm_num
  rw [← Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl he))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl he)),Complex.tan_arg]
  norm_num

theorem image_one_add_I : rotate (1+I) = (1+3*I)/(Real.sqrt 5 : ℂ) := by
  rw [div_eq_mul_inv,←Complex.ofReal_inv]
  simp only [rotate,a,k];generalize (↑(Real.sqrt 5)⁻¹ : ℂ) = r
  ring_nf
  simp only [I_sq]; ring

theorem dist_rot (z w : ℂ) : dist (rotate z) (rotate w) = dist z w := by
  simp only [dist_eq_norm,rotate,←mul_sub,norm_mul,a_norm,one_mul]

theorem affine_isometry (b : ℂ) : Isometry (fun z => rotate z+b) := by
  apply Isometry.of_dist_eq; intro z w
  simpa only [dist_eq_norm,add_sub_add_right_eq_sub] using dist_rot z w

theorem inverse_rotation (z : ℂ) : a⁻¹ * rotate z = z ∧ rotate (a⁻¹*z) = z := by
  have h : a ≠ 0 := norm_ne_zero_iff.mp (a_norm.symm ▸ one_ne_zero)
  simp [rotate,←mul_assoc,h]
end
end SpectralExample.Example61
#print axioms SpectralExample.Example61.coordinates
#print axioms SpectralExample.Example61.a_norm
#print axioms SpectralExample.Example61.angle
#print axioms SpectralExample.Example61.image_one_add_I
#print axioms SpectralExample.Example61.dist_rot
#print axioms SpectralExample.Example61.affine_isometry
#print axioms SpectralExample.Example61.inverse_rotation
