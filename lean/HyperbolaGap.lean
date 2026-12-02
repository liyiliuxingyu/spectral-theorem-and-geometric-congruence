import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! 例 3.5 的几何不变量：在欧氏平面上实际取到的异支最短距离。 -/
open scoped Matrix
namespace SpectralExample.HyperbolaGap
noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def point (x y : ℝ) : Plane := !₂[x,y]
private theorem xcoord (x y : ℝ) : point x y 0 = x := rfl
private theorem ycoord (x y : ℝ) : point x y 1 = y := rfl

/-- x²=a²+b y²；a 是右支顶点离原点的距离。 -/
def On (a b : ℝ) (p : Plane) : Prop := p 0 ^ 2 = a^2 + b*p 1 ^ 2
def gaps (a b : ℝ) : Set ℝ := {d | ∃ p q : Plane,
    On a b p ∧ On a b q ∧ 0 < p 0 ∧ q 0 < 0 ∧ dist p q = d}

private theorem chord_sq (p q : Plane) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

theorem gap_isLeast (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : IsLeast (gaps a b) (2*a) := by
  constructor
  · refine ⟨point a 0,point (-a) 0,?_,?_,ha,neg_lt_zero.mpr ha,?_⟩
    · simp [On,xcoord,ycoord]
    · simp [On,xcoord,ycoord]
    · have h := chord_sq (point a 0) (point (-a) 0)
      simp only [xcoord,ycoord] at h
      nlinarith [(dist_nonneg : 0 ≤ dist (point a 0) (point (-a) 0))]
  · rintro d ⟨p,q,hp,hq,hx,hy,rfl⟩
    unfold On at hp hq
    have hp' : a ≤ p 0 := by nlinarith [mul_nonneg hb (sq_nonneg (p 1))]
    have hq' : q 0 ≤ -a := by nlinarith [mul_nonneg hb (sq_nonneg (q 1))]
    have hu : 0 ≤ p 0 - q 0 := by linarith
    have hd : p 0 - q 0 ≤ dist p q := by nlinarith [chord_sq p q, sq_nonneg (p 1 - q 1),(dist_nonneg : 0 ≤ dist p q)]
    linarith

def r : ℝ := 1 / Real.sqrt 2
theorem r_sq : r^2 = 1/2 := by
  rw [r,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
theorem first_equation (p : Plane) : On r 4 p ↔ 2*(p 0)^2-8*(p 1)^2=1 := by
  unfold On;rw [r_sq];constructor <;> intro h <;> linarith
theorem second_equation (p : Plane) : On 1 1 p ↔ (p 0)^2-(p 1)^2=1 := by
  unfold On;norm_num;constructor <;> intro h <;> linarith
theorem concrete_minima : IsLeast (gaps r 4) (Real.sqrt 2) ∧ IsLeast (gaps 1 1) 2 := by
  have hp : 0 < r := by unfold r; positivity
  have h : 2*r = Real.sqrt 2 := by nlinarith [r_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  exact ⟨h ▸ gap_isLeast r 4 hp (by norm_num), by simpa using gap_isLeast 1 1 (by norm_num) (by norm_num)⟩

/-- 显式合同是双射：横纵分别除以 √2、√8，二次型值逐点不变。 -/
def scale (p : Plane) : Plane := point (p 0/Real.sqrt 2) (p 1/Real.sqrt 8)
def unscale (p : Plane) : Plane := point (p 0*Real.sqrt 2) (p 1*Real.sqrt 8)
theorem scale_inverse : Function.LeftInverse unscale scale ∧ Function.RightInverse unscale scale := by
  constructor <;> intro p <;> ext i <;> fin_cases i <;>
    simp [scale,unscale,xcoord,ycoord,Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2),
      Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<8)]
theorem change_of_variables (p : Plane) :
    2*(scale p 0)^2-8*(scale p 1)^2 = (p 0)^2-(p 1)^2 := by
  simp only [scale,xcoord,ycoord,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
    Real.sq_sqrt (by norm_num : (0:ℝ)≤8)]
  ring
end
end SpectralExample.HyperbolaGap
#print axioms SpectralExample.HyperbolaGap.gap_isLeast
#print axioms SpectralExample.HyperbolaGap.first_equation
#print axioms SpectralExample.HyperbolaGap.second_equation
#print axioms SpectralExample.HyperbolaGap.concrete_minima
#print axioms SpectralExample.HyperbolaGap.scale_inverse
#print axioms SpectralExample.HyperbolaGap.change_of_variables
