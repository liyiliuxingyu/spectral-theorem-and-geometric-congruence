import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# 例 3.5：惯性相同的两条双曲线不全等

源曲线是 2x²−8y²=1，目标曲线是 u²−v²=1。
距离明确采用平方和开平方的欧氏弦长，不采用 ℝ×ℝ 的默认积度量。

证明比排除全平面刚体运动更强：不存在从整个源曲线到目标曲线的保距映射，
因而当然不存在保距双射。不假设映射连续、仿射或保持两条分支。
只使用源曲线上的四个具体点。它们的六个距离迫使像为非退化平行四边形；
四个顶点同在目标双曲线上又迫使其中心为零，最短对角线随即导致矛盾。
-/

namespace SpectralExample.Example35

noncomputable section

abbrev Point := ℝ × ℝ

def sourceForm (p : Point) : ℝ := 2 * p.1 ^ 2 - 8 * p.2 ^ 2
def targetForm (p : Point) : ℝ := p.1 ^ 2 - p.2 ^ 2
def squaredDistance (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
def euclideanDistance (p q : Point) : ℝ := Real.sqrt (squaredDistance p q)

abbrev Source := {p : Point // sourceForm p = 1}
abbrev Target := {p : Point // targetForm p = 1}

def r : ℝ := 1 / Real.sqrt 2

theorem r_sq : r ^ 2 = 1 / 2 := by
  unfold r
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- 书中合同换元的系数为 r 与 r/2，平方分别是 1/2 和 1/8。 -/
def contract (p : Point) : Point := (r * p.1, (r / 2) * p.2)

theorem contract_form (p : Point) : sourceForm (contract p) = targetForm p := by
  calc
    _ = 2 * r ^ 2 * (p.1 ^ 2 - p.2 ^ 2) := by
      simp only [sourceForm, targetForm, contract]
      ring
    _ = targetForm p := by rw [r_sq]; simp [targetForm]

/-- 平方距离非负，因而真正欧氏距离的相等可以安全平方。 -/
theorem squaredDistance_nonneg (p q : Point) : 0 ≤ squaredDistance p q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem squaredDistance_eq_of_distance_eq {p q x y : Point}
    (h : euclideanDistance p q = euclideanDistance x y) :
    squaredDistance p q = squaredDistance x y := by
  have hs := congrArg (fun t : ℝ => t ^ 2) h
  simpa only [euclideanDistance,
    Real.sq_sqrt (squaredDistance_nonneg p q),
    Real.sq_sqrt (squaredDistance_nonneg x y)] using hs

def p : Source := ⟨(r, 0), by
  simp only [sourceForm, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  rw [r_sq]
  norm_num⟩
def m : Source := ⟨(-r, 0), by
  simp only [sourceForm, neg_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  rw [r_sq]
  norm_num⟩
def q : Source := ⟨(3 * r, 1), by
  simp only [sourceForm, one_pow, mul_pow]
  rw [r_sq]
  norm_num⟩
def n : Source := ⟨(-3 * r, -1), by
  simp only [sourceForm, neg_sq, one_pow, mul_pow]
  rw [r_sq]
  norm_num⟩

/-- 四点所有六条边的平方长度；无需用连续性或连通分支。 -/
theorem four_point_profile :
    squaredDistance p.val m.val = 2 ∧
    squaredDistance q.val n.val = 22 ∧
    squaredDistance p.val q.val = 3 ∧
    squaredDistance p.val n.val = 9 ∧
    squaredDistance m.val q.val = 9 ∧
    squaredDistance m.val n.val = 3 := by
  have hr := r_sq
  simp only [p, m, q, n, squaredDistance, Prod.fst, Prod.snd]
  constructor
  · nlinarith only [hr]
  constructor
  · nlinarith only [hr]
  constructor
  · nlinarith only [hr]
  constructor
  · nlinarith only [hr]
  constructor <;> nlinarith only [hr]

/-- 这个距离构型不可能由目标双曲线上的四个点实现。 -/
theorem no_target_four_point_configuration (a b c d : Point)
    (ha : targetForm a = 1) (hb : targetForm b = 1)
    (hc : targetForm c = 1) (hd : targetForm d = 1)
    (hab : squaredDistance a b = 2) (hcd : squaredDistance c d = 22)
    (hac : squaredDistance a c = 3) (had : squaredDistance a d = 9)
    (hbc : squaredDistance b c = 9) (hbd : squaredDistance b d = 3) : False := by
  have hmid :
      (a.1 + b.1 - c.1 - d.1) ^ 2 + (a.2 + b.2 - c.2 - d.2) ^ 2 = 0 := by
    calc
      _ = squaredDistance a c + squaredDistance a d +
          squaredDistance b c + squaredDistance b d -
          squaredDistance a b - squaredDistance c d := by
        simp only [squaredDistance]
        ring
      _ = 0 := by rw [hac, had, hbc, hbd, hab, hcd]; norm_num
  have hmx : a.1 + b.1 = c.1 + d.1 := by
    have hz : (a.1 + b.1 - c.1 - d.1) ^ 2 = 0 := by
      nlinarith only [hmid, sq_nonneg (a.2 + b.2 - c.2 - d.2)]
    have hz' := sq_eq_zero_iff.mp hz
    linarith only [hz']
  have hmy : a.2 + b.2 = c.2 + d.2 := by
    have hz : (a.2 + b.2 - c.2 - d.2) ^ 2 = 0 := by
      nlinarith only [hmid, sq_nonneg (a.1 + b.1 - c.1 - d.1)]
    have hz' := sq_eq_zero_iff.mp hz
    linarith only [hz']
  let sx := a.1 + b.1
  let sy := a.2 + b.2
  let vx := a.1 - b.1
  let vy := a.2 - b.2
  let wx := c.1 - d.1
  let wy := c.2 - d.2
  have hv : vx ^ 2 + vy ^ 2 = 2 := hab
  have hw : wx ^ 2 + wy ^ 2 = 22 := hcd
  have hvw : vx * wx + vy * wy = 6 := by
    calc
      _ = (squaredDistance a d + squaredDistance b c -
          squaredDistance a c - squaredDistance b d) / 2 := by
        dsimp [vx, vy, wx, wy, squaredDistance]
        ring
      _ = 6 := by rw [had, hbc, hac, hbd]; norm_num
  have hdet : (vx * wy - vy * wx) ^ 2 = 8 := by
    calc
      _ = (vx ^ 2 + vy ^ 2) * (wx ^ 2 + wy ^ 2) -
          (vx * wx + vy * wy) ^ 2 := by ring
      _ = 8 := by rw [hv, hw, hvw]; norm_num
  have hdet_ne : vx * wy - vy * wx ≠ 0 := by
    intro hz
    rw [hz] at hdet
    norm_num at hdet
  have hlinear₁ : sx * vx - sy * vy = 0 := by
    dsimp [sx, sy, vx, vy]
    simp only [targetForm] at ha hb
    nlinarith only [ha, hb]
  have hlinear₂ : sx * wx - sy * wy = 0 := by
    dsimp [sx, sy, wx, wy]
    rw [hmx, hmy]
    simp only [targetForm] at hc hd
    nlinarith only [hc, hd]
  have hsx : sx = 0 := by
    have hmul : sx * (vx * wy - vy * wx) = 0 := by
      calc
        _ = (sx * vx - sy * vy) * wy - (sx * wx - sy * wy) * vy := by ring
        _ = 0 := by rw [hlinear₁, hlinear₂]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  have hsy : sy = 0 := by
    have hmul : sy * (vx * wy - vy * wx) = 0 := by
      calc
        _ = (sx * vx - sy * vy) * wx - (sx * wx - sy * wy) * vx := by ring
        _ = 0 := by rw [hlinear₁, hlinear₂]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  have hb₁ : b.1 = -a.1 := by dsimp [sx] at hsx; linarith only [hsx]
  have hb₂ : b.2 = -a.2 := by dsimp [sy] at hsy; linarith only [hsy]
  have hshort : a.1 ^ 2 + a.2 ^ 2 = 1 / 2 := by
    dsimp [squaredDistance] at hab
    rw [hb₁, hb₂] at hab
    nlinarith only [hab]
  simp only [targetForm] at ha
  nlinarith only [ha, hshort, sq_nonneg a.2]

/-- 更强结论：不存在从整条源双曲线到目标双曲线的保距映射。 -/
theorem no_distance_preserving_map :
    ¬ ∃ f : Source → Target, ∀ x y : Source,
      euclideanDistance (f x).val (f y).val = euclideanDistance x.val y.val := by
  rintro ⟨f, hf⟩
  obtain ⟨hpm, hqn, hpq, hpn, hmq, hmn⟩ := four_point_profile
  apply no_target_four_point_configuration (f p).val (f m).val (f q).val (f n).val
    (f p).property (f m).property (f q).property (f n).property
  · exact (squaredDistance_eq_of_distance_eq (hf p m)).trans hpm
  · exact (squaredDistance_eq_of_distance_eq (hf q n)).trans hqn
  · exact (squaredDistance_eq_of_distance_eq (hf p q)).trans hpq
  · exact (squaredDistance_eq_of_distance_eq (hf p n)).trans hpn
  · exact (squaredDistance_eq_of_distance_eq (hf m q)).trans hmq
  · exact (squaredDistance_eq_of_distance_eq (hf m n)).trans hmn

/-- 所有保距双射都被排除，而不只是指定的合同换元。 -/
theorem no_distance_preserving_bijection :
    ¬ ∃ e : Source ≃ Target, ∀ x y : Source,
      euclideanDistance (e x).val (e y).val = euclideanDistance x.val y.val := by
  rintro ⟨e, he⟩
  exact no_distance_preserving_map ⟨e, he⟩

/-- 最终结论使用 Mathlib 的真实欧氏平面及其子集度量。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def coordinates (x : Plane) : Point := (x 0, x 1)
def planePoint (x : Point) : Plane := !₂[x.1, x.2]

@[simp]
theorem coordinates_planePoint (x : Point) : coordinates (planePoint x) = x := by
  cases x
  rfl

theorem plane_distance (x y : Plane) :
    dist x y = euclideanDistance (coordinates x) (coordinates y) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [euclideanDistance, squaredDistance, coordinates, Real.dist_eq, sq_abs]

abbrev HyperbolaA := {x : Plane // sourceForm (coordinates x) = 1}
abbrev HyperbolaB := {x : Plane // targetForm (coordinates x) = 1}

def sourceInPlane (x : Source) : HyperbolaA :=
  ⟨planePoint x.val, by rw [coordinates_planePoint]; exact x.property⟩

/-- 对两条真实欧氏子集，不存在任何保距映射，甚至不需要假设满射。 -/
theorem no_euclidean_isometric_map :
    ¬ ∃ f : HyperbolaA → HyperbolaB, Isometry f := by
  rintro ⟨f, hf⟩
  apply no_distance_preserving_map
  refine ⟨fun x => ⟨coordinates (f (sourceInPlane x)).val, (f (sourceInPlane x)).property⟩, ?_⟩
  intro x y
  calc
    euclideanDistance (coordinates (f (sourceInPlane x)).val)
        (coordinates (f (sourceInPlane y)).val) =
        dist (f (sourceInPlane x)) (f (sourceInPlane y)) :=
      (plane_distance _ _).symm
    _ = dist (sourceInPlane x) (sourceInPlane y) := hf.dist_eq _ _
    _ = euclideanDistance x.val y.val := by
      change dist (planePoint x.val) (planePoint y.val) = _
      rw [plane_distance, coordinates_planePoint, coordinates_planePoint]

/-- 两条双曲线不全等：这里直接排除实际 MetricSpace 上的 IsometryEquiv。 -/
theorem hyperbolas_not_isometric :
    ¬ Nonempty (HyperbolaA ≃ᵢ HyperbolaB) := by
  rintro ⟨e⟩
  exact no_euclidean_isometric_map ⟨e, e.isometry⟩

end
end SpectralExample.Example35

#print axioms SpectralExample.Example35.r_sq
#print axioms SpectralExample.Example35.contract_form
#print axioms SpectralExample.Example35.four_point_profile
#print axioms SpectralExample.Example35.no_target_four_point_configuration
#print axioms SpectralExample.Example35.no_distance_preserving_map
#print axioms SpectralExample.Example35.no_distance_preserving_bijection
#print axioms SpectralExample.Example35.coordinates_planePoint
#print axioms SpectralExample.Example35.plane_distance
#print axioms SpectralExample.Example35.no_euclidean_isometric_map
#print axioms SpectralExample.Example35.hyperbolas_not_isometric
