import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! 例 6.2：关于 y=x 的保距反射，处处不复可微，但其共轭全纯。
通过同一实微分在 1、I 上的值否定复可微性，并列出两种真实差商。 -/
namespace SpectralExample.Example62
open Complex
open scoped ComplexConjugate
noncomputable section
def reflect (z : ℂ) := I*conj z

theorem coords (z : ℂ) : (reflect z).re=z.im ∧ (reflect z).im=z.re := by
  simp [reflect,mul_re,mul_im]
theorem fixed_iff (z : ℂ) : reflect z = z ↔ z.re=z.im := by
  rw [Complex.ext_iff,(coords z).1,(coords z).2]; tauto
theorem example_image : reflect (2+I) = 1+2*I := by
  apply Complex.ext <;> simp [coords,mul_re,mul_im]
theorem involution (z : ℂ) : reflect (reflect z)=z := by
  apply Complex.ext <;> simp [coords]
theorem dist_reflect (z w : ℂ) : dist (reflect z) (reflect w) = dist z w := by
  simp only [dist_eq_norm,reflect,←mul_sub,←map_sub,norm_mul,Complex.norm_I,one_mul,Complex.norm_conj]

theorem real_difference_quotient (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (reflect (z+t)-reflect z)/t = I := by
  have h : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  apply (div_eq_iff h).mpr
  simp [reflect,mul_add]

theorem imag_difference_quotient (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (reflect (z+I*t)-reflect z)/(I*t) = -I := by
  have h : I*(t:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  apply (div_eq_iff h).mpr
  simp [reflect,mul_add,mul_assoc]

private def realMap : ℂ →L[ℝ] ℂ := I • Complex.conjCLE.toContinuousLinearMap

theorem nowhere_complex_differentiable (z : ℂ) : ¬ DifferentiableAt ℂ reflect z := by
  intro hd
  have hR : HasFDerivAt reflect realMap z := realMap.hasFDerivAt
  have h := hR.unique hd.hasDerivAt.complexToReal_fderiv
  have h1 := congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) h
  have hI := congrArg (fun f : ℂ →L[ℝ] ℂ => f I) h
  change I*conj (1:ℂ) = (deriv reflect z)*1 at h1
  change I*conj I = (deriv reflect z)*I at hI
  simp only [map_one,mul_one] at h1
  rw [←h1] at hI
  norm_num at hI

theorem anti_holomorphic : Differentiable ℂ (fun z => conj (reflect z)) := by
  have he : (fun z => conj (reflect z)) = fun z => -I*z := by
    funext z;simp [reflect]
  rw [he]
  fun_prop
end
end SpectralExample.Example62
#print axioms SpectralExample.Example62.coords
#print axioms SpectralExample.Example62.fixed_iff
#print axioms SpectralExample.Example62.example_image
#print axioms SpectralExample.Example62.involution
#print axioms SpectralExample.Example62.dist_reflect
#print axioms SpectralExample.Example62.real_difference_quotient
#print axioms SpectralExample.Example62.imag_difference_quotient
#print axioms SpectralExample.Example62.nowhere_complex_differentiable
#print axioms SpectralExample.Example62.anti_holomorphic
