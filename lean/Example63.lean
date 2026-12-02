import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! 例 6.3：在 1+i 处直接比较两个切向量；同时检验导数、共形性和非等距见证。 -/
namespace SpectralExample.Example63
open Complex
noncomputable section
def f (z : ℂ) := z^2
def p : ℂ := 1+I

theorem exact_increment (z h : ℂ) : f (z+h)-f z=2*z*h+h^2 := by unfold f; ring
theorem derivative (z : ℂ) : HasDerivAt f (2*z) z := by
  simpa [f] using (hasDerivAt_id z).pow 2
theorem tangent_vectors :
    deriv f p * 1 = 2+2*I ∧ deriv f p * I = -2+2*I := by
  rw [(derivative p).deriv]
  constructor <;> dsimp [p] <;> ring_nf
  simp [I_sq,add_comm]
theorem orthogonal_images :
    (deriv f p*1).re*(deriv f p*I).re + (deriv f p*1).im*(deriv f p*I).im = 0 := by
  rw [tangent_vectors.1,tangent_vectors.2];norm_num [mul_re,mul_im]
theorem tangent_scale (v : ℂ) : ‖deriv f p*v‖ = (2*Real.sqrt 2)*‖v‖ := by
  rw [norm_mul,(derivative p).deriv,norm_mul]
  have hp : ‖p‖ = Real.sqrt 2 := by rw [Complex.norm_def]; congr 1;norm_num [p,normSq_apply]
  rw [hp]; norm_num
theorem tangent_rotation : (deriv f p).arg = Real.pi/4 := by
  rw [(derivative p).deriv]
  change Complex.arg ((2:ℝ)*p) = _
  rw [arg_real_mul (hr:=by norm_num)]
  have hp : 0<p.re := by norm_num [p]
  rw [← Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hp))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hp)),Complex.tan_arg]
  norm_num [p,Real.arctan_one]
theorem conformal_off_zero {z : ℂ} (hz : z≠0) : ConformalAt f z := by
  apply (derivative z).differentiableAt.conformalAt
  rw [(derivative z).deriv];exact mul_ne_zero (by norm_num) hz
theorem at_zero : deriv f 0=0 := by rw [(derivative 0).deriv,mul_zero]
theorem two_distances : dist (1:ℂ) 2=1 ∧ dist (f 1) (f 2)=3 := by
  constructor <;> norm_num [dist_eq_norm,f]
theorem no_isometry : ¬ Isometry f := by
  intro h
  have he := h.dist_eq (1:ℂ) 2
  rw [two_distances.1,two_distances.2] at he;norm_num at he
end
end SpectralExample.Example63
#print axioms SpectralExample.Example63.exact_increment
#print axioms SpectralExample.Example63.derivative
#print axioms SpectralExample.Example63.tangent_vectors
#print axioms SpectralExample.Example63.orthogonal_images
#print axioms SpectralExample.Example63.tangent_scale
#print axioms SpectralExample.Example63.tangent_rotation
#print axioms SpectralExample.Example63.conformal_off_zero
#print axioms SpectralExample.Example63.at_zero
#print axioms SpectralExample.Example63.two_distances
#print axioms SpectralExample.Example63.no_isometry
