import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! 例 1.4：同一退化 Hessian 不决定极值类型。导数均使用实际 `HasDerivAt` / `deriv`。
球用 x²+y²<r² 表述，明确是欧氏球而不是乘积空间默认的最大值范数球。 -/
namespace SpectralExample.Example14
noncomputable section

abbrev Point := ℝ × ℝ
def family (k : ℝ) (p : Point) : ℝ := p.1 ^ 2 + k * p.2 ^ 4
def fPlus : Point → ℝ := family 1
def fMinus : Point → ℝ := family (-1)
def fZero : Point → ℝ := family 0
def sqRadius (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2
def StrictMinimumInBall (f : Point → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ p : Point, sqRadius p < r ^ 2 → p ≠ 0 → f 0 < f p

theorem family_origin (k : ℝ) : family k 0 = 0 := by simp [family]

theorem partial_x_hasDerivAt (k x y : ℝ) :
    HasDerivAt (fun s : ℝ => family k (s, y)) (2 * x) x := by
  convert ((hasDerivAt_id x).pow 2).add_const (k * y ^ 4) using 1
  simp only [id_eq]
  ring

theorem partial_y_hasDerivAt (k x y : ℝ) :
    HasDerivAt (fun s : ℝ => family k (x, s)) (4 * k * y ^ 3) y := by
  convert (((hasDerivAt_id y).pow 4).const_mul k).const_add (x ^ 2) using 1
  simp only [id_eq]
  ring

theorem partial_x (k x y : ℝ) : deriv (fun s : ℝ => family k (s, y)) x = 2 * x :=
  (partial_x_hasDerivAt k x y).deriv

theorem partial_y (k x y : ℝ) : deriv (fun s : ℝ => family k (x, s)) y = 4 * k * y ^ 3 :=
  (partial_y_hasDerivAt k x y).deriv

theorem critical_origin (k : ℝ) :
    deriv (fun x : ℝ => family k (x, 0)) 0 = 0 ∧
    deriv (fun y : ℝ => family k (0, y)) 0 = 0 := by
  simp [partial_x, partial_y]

/-- 按 xx, xy, yx, yy 顺序列出四个实际二阶偏导。 -/
theorem hessian_origin (k : ℝ) :
    deriv (fun x : ℝ => deriv (fun s : ℝ => family k (s, 0)) x) 0 = 2 ∧
    deriv (fun y : ℝ => deriv (fun s : ℝ => family k (s, y)) 0) 0 = 0 ∧
    deriv (fun x : ℝ => deriv (fun s : ℝ => family k (x, s)) 0) 0 = 0 ∧
    deriv (fun y : ℝ => deriv (fun s : ℝ => family k (0, s)) y) 0 = 0 := by
  simp only [partial_x, partial_y]
  have hx : HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hy : HasDerivAt (fun y : ℝ => 4 * k * y ^ 3) 0 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (4 * k) using 1
    norm_num
  exact ⟨hx.deriv, by simp, by simp, hy.deriv⟩

def along (k : ℝ) (v : Point) (t : ℝ) : ℝ := family k (t * v.1, t * v.2)

theorem along_hasDerivAt (k : ℝ) (v : Point) (t : ℝ) :
    HasDerivAt (along k v) (2 * t * v.1 ^ 2 + 4 * k * t ^ 3 * v.2 ^ 4) t := by
  convert (((hasDerivAt_id t).mul_const v.1).pow 2).add
    ((((hasDerivAt_id t).mul_const v.2).pow 4).const_mul k) using 1
  simp only [id_eq]
  ring

theorem along_deriv (k : ℝ) (v : Point) (t : ℝ) :
    deriv (along k v) t = 2 * t * v.1 ^ 2 + 4 * k * t ^ 3 * v.2 ^ 4 :=
  (along_hasDerivAt k v t).deriv

theorem along_second_hasDerivAt (k : ℝ) (v : Point) :
    HasDerivAt (deriv (along k v)) (2 * v.1 ^ 2) 0 := by
  simp only [show deriv (along k v) =
    (fun t : ℝ => 2 * t * v.1 ^ 2 + 4 * k * t ^ 3 * v.2 ^ 4) from funext (along_deriv k v)]
  convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (v.1 ^ 2)).add
    ((((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (4 * k)).mul_const (v.2 ^ 4))
    using 1
  norm_num

/-- 对任意方向，三例在原点的一、二阶方向导数完全相同。 -/
theorem directional_derivatives_origin (k : ℝ) (v : Point) :
    deriv (along k v) 0 = 0 ∧ deriv (deriv (along k v)) 0 = 2 * v.1 ^ 2 := by
  exact ⟨by simp [along_deriv], (along_second_hasDerivAt k v).deriv⟩

theorem plus_positive_away (p : Point) (hp : p ≠ 0) : 0 < fPlus p := by
  have hy : 0 ≤ p.2 ^ 4 := by positivity
  by_cases hx : p.1 = 0
  · have hny : p.2 ≠ 0 := fun h => hp (Prod.ext hx h)
    have hpos : 0 < p.2 ^ 4 := by
      nlinarith [sq_pos_of_ne_zero (pow_ne_zero 2 hny)]
    simpa [fPlus, family, hx] using hpos
  · have hpos := sq_pos_of_ne_zero hx
    simpa [fPlus, family] using add_pos_of_pos_of_nonneg hpos hy

theorem plus_strict_minimum : StrictMinimumInBall fPlus := by
  refine ⟨1, by norm_num, ?_⟩
  intro p _ hp
  simpa [fPlus, family] using plus_positive_away p hp

theorem plus_local_minimum : IsLocalMin fPlus 0 := by
  apply Filter.Eventually.of_forall
  intro p
  simpa [fPlus, family] using add_nonneg (sq_nonneg p.1) (show 0 ≤ p.2 ^ 4 by positivity)

theorem zero_nonnegative (p : Point) : fZero 0 ≤ fZero p := by
  simpa [fZero, family] using sq_nonneg p.1

theorem zero_local_minimum : IsLocalMin fZero 0 := by
  exact Filter.Eventually.of_forall zero_nonnegative

/-- 在每个欧氏开球中，零例都有异于原点的等值点。 -/
theorem zero_flat_in_every_ball (r : ℝ) (hr : 0 < r) :
    ∃ p : Point, p ≠ 0 ∧ sqRadius p < r ^ 2 ∧ fZero p = fZero 0 := by
  refine ⟨(0, r / 2), ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h'
    linarith
  · dsimp [sqRadius]
    nlinarith [sq_pos_of_pos hr]
  · simp [fZero, family]

theorem zero_not_strict_minimum : ¬ StrictMinimumInBall fZero := by
  rintro ⟨r, hr, hmin⟩
  obtain ⟨p, hp, hball, heq⟩ := zero_flat_in_every_ball r hr
  have h := hmin p hball hp
  rw [heq] at h
  exact lt_irrefl _ h

/-- 在任意半径的欧氏开球内给出正值点和负值点，故负例为鞍点。 -/
theorem minus_signs_in_every_ball (r : ℝ) (hr : 0 < r) :
    ∃ p q : Point, p ≠ 0 ∧ q ≠ 0 ∧
      sqRadius p < r ^ 2 ∧ sqRadius q < r ^ 2 ∧
      fMinus 0 < fMinus p ∧ fMinus q < fMinus 0 := by
  have hhalf : 0 < r / 2 := by linarith
  refine ⟨(r / 2, 0), (0, r / 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h'
    linarith
  · intro h
    have h' := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h'
    linarith
  · dsimp [sqRadius]
    nlinarith [sq_pos_of_pos hr]
  · dsimp [sqRadius]
    nlinarith [sq_pos_of_pos hr]
  · simpa [fMinus, family] using sq_pos_of_pos hhalf
  · have hpow : 0 < (r / 2) ^ 4 := pow_pos hhalf 4
    simpa [fMinus, family] using neg_neg_of_pos hpow

end
end SpectralExample.Example14

#print axioms SpectralExample.Example14.family_origin
#print axioms SpectralExample.Example14.partial_x_hasDerivAt
#print axioms SpectralExample.Example14.partial_y_hasDerivAt
#print axioms SpectralExample.Example14.partial_x
#print axioms SpectralExample.Example14.partial_y
#print axioms SpectralExample.Example14.critical_origin
#print axioms SpectralExample.Example14.hessian_origin
#print axioms SpectralExample.Example14.along_hasDerivAt
#print axioms SpectralExample.Example14.along_deriv
#print axioms SpectralExample.Example14.along_second_hasDerivAt
#print axioms SpectralExample.Example14.directional_derivatives_origin
#print axioms SpectralExample.Example14.plus_positive_away
#print axioms SpectralExample.Example14.plus_strict_minimum
#print axioms SpectralExample.Example14.plus_local_minimum
#print axioms SpectralExample.Example14.zero_nonnegative
#print axioms SpectralExample.Example14.zero_local_minimum
#print axioms SpectralExample.Example14.zero_flat_in_every_ball
#print axioms SpectralExample.Example14.zero_not_strict_minimum
#print axioms SpectralExample.Example14.minus_signs_in_every_ball
