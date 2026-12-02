import RotationAngle

/-!
# 例1.1：单位圆上的极值、全部取等方向与主轴长度

在真实实数坐标上证明上下界及取等充要条件，不把若干样点当作全局最值证明。
角度给出 mod π 的完整表述；半轴长度用平方和开方的欧氏长度明确计算。
-/

namespace SpectralExample.Example11
noncomputable section

def UnitCircle (p : Point) : Prop := p.1 ^ 2 + p.2 ^ 2 = 1
def maxDirection : Point := (2 * normalization, normalization)
def minDirection : Point := (-normalization, 2 * normalization)
def opposite (p : Point) : Point := (-p.1, -p.2)
def scalePoint (s : ℝ) (p : Point) : Point := (s * p.1, s * p.2)
def radius (p : Point) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
def circlePoint (t : ℝ) : Point := (Real.cos t, Real.sin t)
def angularValue (t : ℝ) : ℝ := qA (circlePoint t)

theorem normalization_pos : 0 < normalization := by
  unfold normalization
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

/-- 平方余项直接给出所有单位圆点上的下界和上界。 -/
theorem circle_bounds (p : Point) (hp : UnitCircle p) : 1 ≤ qA p ∧ qA p ≤ 6 := by
  unfold UnitCircle at hp
  unfold qA
  constructor
  · nlinarith only [hp, sq_nonneg (2 * p.1 + p.2)]
  · nlinarith only [hp, sq_nonneg (p.1 - 2 * p.2)]

theorem maximum_line_iff (p : Point) (hp : UnitCircle p) :
    qA p = 6 ↔ p.1 = 2 * p.2 := by
  unfold UnitCircle at hp
  unfold qA
  constructor
  · intro h
    have hz : (p.1 - 2 * p.2) ^ 2 = 0 := by nlinarith only [hp, h]
    have := sq_eq_zero_iff.mp hz
    linarith only [this]
  · intro h
    rw [h] at hp ⊢
    nlinarith only [hp]

theorem minimum_line_iff (p : Point) (hp : UnitCircle p) :
    qA p = 1 ↔ p.2 = -2 * p.1 := by
  unfold UnitCircle at hp
  unfold qA
  constructor
  · intro h
    have hz : (2 * p.1 + p.2) ^ 2 = 0 := by nlinarith only [hp, h]
    have := sq_eq_zero_iff.mp hz
    linarith only [this]
  · intro h
    rw [h] at hp ⊢
    nlinarith only [hp]

/-- 最大值取到的点恰好是所列的一对相反单位向量。 -/
theorem maximum_directions_iff (p : Point) (hp : UnitCircle p) :
    qA p = 6 ↔ p = maxDirection ∨ p = opposite maxDirection := by
  constructor
  · intro h
    have hx := (maximum_line_iff p hp).mp h
    have hc := hp
    unfold UnitCircle at hc
    rw [hx] at hc
    have hs : p.2 ^ 2 = normalization ^ 2 := by nlinarith only [hc, normalization_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hy | hy
    · left
      apply Prod.ext
      · change p.1 = 2 * normalization
        rw [hx, hy]
      · exact hy
    · right
      apply Prod.ext
      · change p.1 = -(2 * normalization)
        rw [hx, hy]
        ring
      · exact hy
  · rintro (h | h)
    · rw [h]
      simp only [maxDirection, qA, Prod.fst, Prod.snd]
      nlinarith only [normalization_sq]
    · rw [h]
      simp only [opposite, maxDirection, qA, Prod.fst, Prod.snd]
      nlinarith only [normalization_sq]

/-- 最小值取到的点恰好是与最大方向垂直的一对单位向量。 -/
theorem minimum_directions_iff (p : Point) (hp : UnitCircle p) :
    qA p = 1 ↔ p = minDirection ∨ p = opposite minDirection := by
  constructor
  · intro h
    have hy := (minimum_line_iff p hp).mp h
    have hc := hp
    unfold UnitCircle at hc
    rw [hy] at hc
    have hs : p.1 ^ 2 = normalization ^ 2 := by nlinarith only [hc, normalization_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hx | hx
    · right
      apply Prod.ext
      · change p.1 = -(-normalization)
        simpa using hx
      · change p.2 = -(2 * normalization)
        rw [hy, hx]
        ring
    · left
      apply Prod.ext
      · exact hx
      · change p.2 = 2 * normalization
        rw [hy, hx]
        ring
  · rintro (h | h)
    · rw [h]
      simp only [minDirection, qA, Prod.fst, Prod.snd]
      nlinarith only [normalization_sq]
    · rw [h]
      simp only [opposite, minDirection, qA, Prod.fst, Prod.snd]
      nlinarith only [normalization_sq]

theorem opposite_unit {p : Point} (hp : UnitCircle p) : UnitCircle (opposite p) := by
  simpa only [UnitCircle, opposite, neg_sq] using hp

theorem max_direction_unit : UnitCircle maxDirection := by
  simp only [UnitCircle, maxDirection, Prod.fst, Prod.snd]
  nlinarith only [normalization_sq]

theorem min_direction_unit : UnitCircle minDirection := by
  simp only [UnitCircle, minDirection, Prod.fst, Prod.snd]
  nlinarith only [normalization_sq]

theorem extrema_attained :
    (∃ p : Point, UnitCircle p ∧ qA p = 6) ∧
    (∃ p : Point, UnitCircle p ∧ qA p = 1) := by
  constructor
  · exact ⟨maxDirection, max_direction_unit,
      (maximum_directions_iff maxDirection max_direction_unit).mpr (Or.inl rfl)⟩
  · exact ⟨minDirection, min_direction_unit,
      (minimum_directions_iff minDirection min_direction_unit).mpr (Or.inl rfl)⟩

theorem max_directions_distinct : maxDirection ≠ opposite maxDirection := by
  intro h
  have he := congrArg Prod.snd h
  change normalization = -normalization at he
  linarith only [he, normalization_pos]

theorem min_directions_distinct : minDirection ≠ opposite minDirection := by
  intro h
  have he := congrArg Prod.fst h
  change -normalization = -(-normalization) at he
  linarith only [he, normalization_pos]

theorem principal_directions_orthogonal :
    maxDirection.1 * minDirection.1 + maxDirection.2 * minDirection.2 = 0 := by
  unfold maxDirection minDirection
  ring

theorem circlePoint_unit (t : ℝ) : UnitCircle (circlePoint t) :=
  Real.cos_sq_add_sin_sq t

theorem double_angle_formula (t : ℝ) :
    angularValue t = 7 / 2 + 3 / 2 * Real.cos (2 * t) + 2 * Real.sin (2 * t) := by
  unfold angularValue qA circlePoint
  rw [Real.cos_two_mul, Real.sin_two_mul]
  nlinarith only [Real.cos_sq_add_sin_sq t]

theorem phase_cos_sin :
    Real.cos (2 * rotationAngle) = 3 / 5 ∧ Real.sin (2 * rotationAngle) = 4 / 5 := by
  obtain ⟨hc, hs⟩ := rotationAngle_cos_sin
  constructor
  · rw [Real.cos_two_mul, hc]
    nlinarith only [normalization_sq]
  · rw [Real.sin_two_mul, hc, hs]
    nlinarith only [normalization_sq]

theorem phase_formula (t : ℝ) :
    angularValue t = 7 / 2 + 5 / 2 * Real.cos (2 * t - 2 * rotationAngle) := by
  rw [double_angle_formula, Real.cos_sub, phase_cos_sin.1, phase_cos_sin.2]
  ring

/-- 不省略周期：所有最大角度正是 α+kπ。 -/
theorem maximum_angles_iff (t : ℝ) :
    angularValue t = 6 ↔ ∃ k : ℤ, t = rotationAngle + (k : ℝ) * Real.pi := by
  rw [phase_formula]
  constructor
  · intro h
    have hc : Real.cos (2*t-2*rotationAngle) = 1 := by linarith only [h]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hc
    refine ⟨k, ?_⟩
    nlinarith only [hk]
  · rintro ⟨k, hk⟩
    rw [show 2*t-2*rotationAngle = (k : ℝ)*(2*Real.pi) by nlinarith only [hk]]
    rw [Real.cos_int_mul_two_pi]
    norm_num

/-- 所有最小角度正是 α+π/2+kπ。 -/
theorem minimum_angles_iff (t : ℝ) :
    angularValue t = 1 ↔
      ∃ k : ℤ, t = rotationAngle + Real.pi / 2 + (k : ℝ) * Real.pi := by
  rw [phase_formula]
  constructor
  · intro h
    have hc : Real.cos (2*t-2*rotationAngle) = -1 := by linarith only [h]
    have hc' : Real.cos ((2*t-2*rotationAngle)-Real.pi) = 1 := by
      rw [Real.cos_sub]
      simp [hc]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hc'
    refine ⟨k, ?_⟩
    nlinarith only [hk]
  · rintro ⟨k, hk⟩
    rw [show 2*t-2*rotationAngle = (k : ℝ)*(2*Real.pi)+Real.pi by nlinarith only [hk]]
    rw [Real.cos_int_mul_two_pi_add_pi]
    norm_num

theorem circlePoint_at_rotationAngle : circlePoint rotationAngle = maxDirection := by
  apply Prod.ext
  · exact rotationAngle_cos_sin.1
  · exact rotationAngle_cos_sin.2

theorem circlePoint_at_perpendicular :
    circlePoint (rotationAngle + Real.pi / 2) = minDirection := by
  apply Prod.ext
  · simp [circlePoint, minDirection, Real.cos_add, rotationAngle_cos_sin.2]
  · simp [circlePoint, minDirection, Real.sin_add, rotationAngle_cos_sin.1]

theorem qA_scale (s : ℝ) (p : Point) : qA (scalePoint s p) = s ^ 2 * qA p := by
  unfold qA scalePoint
  ring

theorem radius_scale (p : Point) (hp : UnitCircle p) (s : ℝ) (hs : 0 ≤ s) :
    radius (scalePoint s p) = s := by
  unfold radius scalePoint
  have he : (s * p.1) ^ 2 + (s * p.2) ^ 2 = s ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
  rw [he, hp, mul_one, Real.sqrt_sq hs]

/-- 任意单位方向的正向交点到原点的距离，确实等于 1/√q。 -/
theorem radial_unit_level_iff (p : Point) (hp : UnitCircle p) (s : ℝ) (hs : 0 ≤ s) :
    qA (scalePoint s p) = 1 ↔ s = 1 / Real.sqrt (qA p) := by
  have hpos : 0 < qA p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (circle_bounds p hp).1
  have hnonzero := ne_of_gt hpos
  let r : ℝ := 1 / Real.sqrt (qA p)
  have hrpos : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hr : r ^ 2 * qA p = 1 := by
    dsimp [r]
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp [hnonzero]
  rw [qA_scale]
  constructor
  · intro h
    have hsquare : s ^ 2 = r ^ 2 := mul_right_cancel₀ hnonzero (h.trans hr.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h | h
    · exact h
    · exfalso
      linarith only [h, hs, hrpos]
  · intro h
    rw [h]
    exact hr

theorem principal_semiaxis_lengths :
    qA (scalePoint (1 / Real.sqrt 6) maxDirection) = 1 ∧
    radius (scalePoint (1 / Real.sqrt 6) maxDirection) = 1 / Real.sqrt 6 ∧
    qA minDirection = 1 ∧ radius minDirection = 1 := by
  have hmax : qA maxDirection = 6 :=
    (maximum_directions_iff maxDirection max_direction_unit).mpr (Or.inl rfl)
  have hmin : qA minDirection = 1 :=
    (minimum_directions_iff minDirection min_direction_unit).mpr (Or.inl rfl)
  have hs : 0 ≤ 1 / Real.sqrt (6 : ℝ) := by positivity
  refine ⟨?_, radius_scale maxDirection max_direction_unit _ hs, hmin, ?_⟩
  · apply (radial_unit_level_iff maxDirection max_direction_unit _ hs).mpr
    rw [hmax]
  · unfold radius
    rw [min_direction_unit]
    norm_num

end
end SpectralExample.Example11

#print axioms SpectralExample.Example11.circle_bounds
#print axioms SpectralExample.Example11.maximum_directions_iff
#print axioms SpectralExample.Example11.minimum_directions_iff
#print axioms SpectralExample.Example11.extrema_attained
#print axioms SpectralExample.Example11.max_directions_distinct
#print axioms SpectralExample.Example11.min_directions_distinct
#print axioms SpectralExample.Example11.principal_directions_orthogonal
#print axioms SpectralExample.Example11.double_angle_formula
#print axioms SpectralExample.Example11.phase_cos_sin
#print axioms SpectralExample.Example11.phase_formula
#print axioms SpectralExample.Example11.maximum_angles_iff
#print axioms SpectralExample.Example11.minimum_angles_iff
#print axioms SpectralExample.Example11.radial_unit_level_iff
#print axioms SpectralExample.Example11.principal_semiaxis_lengths
