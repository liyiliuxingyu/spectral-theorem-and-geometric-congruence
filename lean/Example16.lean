import EllipseCongruence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! 例 1.6：由参数曲线的真实一、二阶导数计算曲率，坐标范数用欧氏公式。 -/
namespace SpectralExample.Example16
noncomputable section
def γ (a b t : ℝ) : Point := (a*Real.cos t,b*Real.sin t)
def v (a b t : ℝ) : Point := (a*(-Real.sin t),b*Real.cos t)
def acc (a b t : ℝ) : Point := (a*(-Real.cos t),b*(-Real.sin t))
def rot (x : Point) := forward normalization x

theorem first (a b t : ℝ) : HasDerivAt (γ a b) (v a b t) t :=
  ((Real.hasDerivAt_cos t).const_mul a).prodMk ((Real.hasDerivAt_sin t).const_mul b)
theorem second (a b t : ℝ) : HasDerivAt (v a b) (acc a b t) t :=
  ((Real.hasDerivAt_sin t).neg.const_mul a).prodMk ((Real.hasDerivAt_cos t).const_mul b)

private theorem rotated {f g : ℝ → ℝ} {u w t : ℝ}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun s => rot (f s,g s)) (rot (u,w)) t :=
  (((hf.const_mul 2).sub hg).const_mul normalization).prodMk
    ((hf.add (hg.const_mul 2)).const_mul normalization)

theorem first_rot (a b t : ℝ) :
    HasDerivAt (fun s => rot (γ a b s)) (rot (v a b t)) t :=
  rotated ((Real.hasDerivAt_cos t).const_mul a) ((Real.hasDerivAt_sin t).const_mul b)
theorem second_rot (a b t : ℝ) :
    HasDerivAt (fun s => rot (v a b s)) (rot (acc a b t)) t :=
  rotated ((Real.hasDerivAt_sin t).neg.const_mul a) ((Real.hasDerivAt_cos t).const_mul b)

def det (x y : Point) : ℝ := x.1*y.2-x.2*y.1
def eNorm (x : Point) : ℝ := Real.sqrt (x.1^2+x.2^2)
def curvature (g : ℝ → Point) (t : ℝ) : ℝ :=
  |det (deriv g t) (deriv (deriv g) t)| / (eNorm (deriv g t))^3

theorem det_rot (x y : Point) : det (rot x) (rot y) = det x y := by
  calc
    _ = (5*normalization^2)*det x y := by simp only [rot,forward,det];ring
    _ = _ := by rw [normalization_sq];ring

theorem norm_rot (x : Point) : eNorm (rot x) = eNorm x := by
  unfold eNorm
  congr 1
  calc
    _ = (5*normalization^2)*(x.1^2+x.2^2) := by simp only [rot,forward];ring
    _ = _ := by rw [normalization_sq]; ring

theorem det_ellipse (a b t : ℝ) : det (v a b t) (acc a b t) = a*b := by
  calc
    _ = a*b*(Real.sin t^2+Real.cos t^2) := by simp only [v,acc,det];ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem speed (a b t : ℝ) :
    eNorm (v a b t) = Real.sqrt (a^2*Real.sin t^2+b^2*Real.cos t^2) := by
  unfold eNorm v;congr 1;ring

theorem regular {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) : 0 < eNorm (v a b t) := by
  rw [speed,Real.sqrt_pos]
  by_cases h : Real.sin t = 0
  · have hc := Real.sin_sq_add_cos_sq t
    rw [h] at hc ⊢
    nlinarith [sq_pos_of_pos hb]
  · have hp := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero h)
    nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (Real.cos t))]

theorem formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    curvature (γ a b) t = a*b / (Real.sqrt (a^2*Real.sin t^2+b^2*Real.cos t^2))^3 := by
  have h : deriv (γ a b) = v a b := funext fun x => (first a b x).deriv
  rw [curvature,h,(second a b t).deriv,det_ellipse,abs_of_pos (mul_pos ha hb),speed]

theorem curvature_rot (a b t : ℝ) :
    curvature (fun s => rot (γ a b s)) t = curvature (γ a b) t := by
  have h : deriv (γ a b) = v a b := funext fun x => (first a b x).deriv
  have hr : deriv (fun s => rot (γ a b s)) = fun s => rot (v a b s) :=
    funext fun x => (first_rot a b x).deriv
  rw [curvature,curvature,hr,h,(second a b t).deriv,(second_rot a b t).deriv,det_rot,norm_rot]

theorem axis_values {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    curvature (γ a b) 0 = a/b^2 ∧ curvature (γ a b) (Real.pi/2) = b/a^2 := by
  constructor <;> rw [formula ha hb]
  · simp only [Real.sin_zero,Real.cos_zero,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,
      mul_zero,zero_add,mul_one,Real.sqrt_sq hb.le]
    field_simp;ring
  · simp only [Real.sin_pi_div_two,Real.cos_pi_div_two,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,
      mul_zero,add_zero,mul_one,Real.sqrt_sq ha.le]
    field_simp;ring

def a0 : ℝ := 1/Real.sqrt 6
theorem values : curvature (γ a0 1) 0 = 1/Real.sqrt 6 ∧
    curvature (γ a0 1) (Real.pi/2) = 6 := by
  have ha : 0 < a0 := by unfold a0; positivity
  have h := axis_values ha (by norm_num : (0:ℝ)<1)
  constructor
  · simpa [a0] using h.1
  · rw [h.2,show a0 ^ 2=1/6 by exact shortNormalization_sq];norm_num

theorem corresponding_points :
    rot (γ a0 1 0) = (2/Real.sqrt 30,1/Real.sqrt 30) ∧
    rot (γ a0 1 (Real.pi/2)) = (-normalization,2*normalization) := by
  simpa [rot,γ,a0] using And.intro shortAxisEndpoints.2.2.1 longAxisEndpoints.2.2.1

theorem rotated_values : curvature (fun s => rot (γ a0 1 s)) 0 = 1/Real.sqrt 6 ∧
    curvature (fun s => rot (γ a0 1 s)) (Real.pi/2) = 6 := by
  simpa only [curvature_rot] using values
theorem long_tip_more_curved :
    curvature (γ a0 1) 0 < curvature (γ a0 1) (Real.pi/2) := by
  rw [values.1,values.2]
  have hs : 0 < Real.sqrt (6:ℝ) := by positivity
  apply (div_lt_iff₀ hs).mpr
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6), Real.sqrt_nonneg (6:ℝ)]

/-- 对一个镜面反射，有向面积变号而欧氏速度不变。 -/
def mir (x : Point) : Point := (-x.1,x.2)
theorem mirror_law (x y : Point) :
    det (mir x) (mir y) = -det x y ∧ eNorm (mir x) = eNorm x := by
  constructor
  · simp only [mir,det];ring
  · simp [mir,eNorm]

end
end SpectralExample.Example16
#print axioms SpectralExample.Example16.first
#print axioms SpectralExample.Example16.second
#print axioms SpectralExample.Example16.first_rot
#print axioms SpectralExample.Example16.second_rot
#print axioms SpectralExample.Example16.det_rot
#print axioms SpectralExample.Example16.norm_rot
#print axioms SpectralExample.Example16.det_ellipse
#print axioms SpectralExample.Example16.speed
#print axioms SpectralExample.Example16.regular
#print axioms SpectralExample.Example16.formula
#print axioms SpectralExample.Example16.curvature_rot
#print axioms SpectralExample.Example16.axis_values
#print axioms SpectralExample.Example16.values
#print axioms SpectralExample.Example16.corresponding_points
#print axioms SpectralExample.Example16.rotated_values
#print axioms SpectralExample.Example16.long_tip_more_curved
#print axioms SpectralExample.Example16.mirror_law
