import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 例 1.2：真实单位球面上的方向导、乘子与全局极值

空间采用 EuclideanSpace ℝ (Fin 3)，约束是 Metric.sphere 0 1。
先验证目标与约束沿任意真实直线的 HasDerivAt，再把所有方向上的
乘子条件转换为实际矩阵特征方程。全局界独立由两个平方和恒等式
证明，不以驻点候选列表代替全局比较；同时给出全部等号条件。
-/

namespace SpectralExample.Example12
open scoped Matrix InnerProductSpace
noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 3)

def vec (a b c : ℝ) : Point := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]
@[simp] theorem vec_zero (a b c : ℝ) : vec a b c 0 = a := rfl
@[simp] theorem vec_one (a b c : ℝ) : vec a b c 1 = b := rfl
@[simp] theorem vec_two (a b c : ℝ) : vec a b c 2 = c := rfl

def objective (p : Point) : ℝ :=
  4 * (p 0) ^ 2 + 4 * p 0 * p 1 + 4 * (p 1) ^ 2 + (p 2) ^ 2
def constraint (p : Point) : ℝ := (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2
def UnitSphere : Set Point := Metric.sphere 0 1

theorem unitSphere_iff (p : Point) : p ∈ UnitSphere ↔ constraint p = 1 := by
  unfold UnitSphere
  rw [EuclideanSpace.sphere_zero_eq 1 (by norm_num)]
  simp [constraint, Fin.sum_univ_succ, add_assoc]

theorem unitSphere_ne_zero (p : Point) (hp : p ∈ UnitSphere) : p ≠ 0 := by
  intro h
  have hs := (unitSphere_iff p).mp hp
  simp [h, constraint] at hs

def differentialF (p v : Point) : ℝ :=
  (8 * p 0 + 4 * p 1) * v 0 + (4 * p 0 + 8 * p 1) * v 1 + 2 * p 2 * v 2
def differentialG (p v : Point) : ℝ :=
  2 * p 0 * v 0 + 2 * p 1 * v 1 + 2 * p 2 * v 2

private theorem line_coordinate_hasDerivAt (p v : Point) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := by
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)

/-- 真实沿直线的方向导，定义于欧氏三维空间的任意点、任意方向。 -/
theorem objective_line_hasDerivAt (p v : Point) :
    HasDerivAt (fun t : ℝ => objective (p + t • v)) (differentialF p v) 0 := by
  have h0 := line_coordinate_hasDerivAt p v 0
  have h1 := line_coordinate_hasDerivAt p v 1
  have h2 := line_coordinate_hasDerivAt p v 2
  have h := ((((h0.pow 2).const_mul 4).add ((h0.const_mul 4).mul h1)).add
    ((h1.pow 2).const_mul 4)).add (h2.pow 2)
  convert h using 1
  all_goals simp [objective, differentialF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  all_goals ring

theorem constraint_line_hasDerivAt (p v : Point) :
    HasDerivAt (fun t : ℝ => constraint (p + t • v)) (differentialG p v) 0 := by
  have h := (((line_coordinate_hasDerivAt p v 0).pow 2).add
    ((line_coordinate_hasDerivAt p v 1).pow 2)).add
    ((line_coordinate_hasDerivAt p v 2).pow 2)
  convert h using 1
  all_goals simp [constraint, differentialG, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem objective_directional_deriv (p v : Point) :
    deriv (fun t : ℝ => objective (p + t • v)) 0 = differentialF p v :=
  (objective_line_hasDerivAt p v).deriv

theorem constraint_directional_deriv (p v : Point) :
    deriv (fun t : ℝ => constraint (p + t • v)) 0 = differentialG p v :=
  (constraint_line_hasDerivAt p v).deriv

/-- 球面上约束导数不为零：沿径向的导数恒为2。 -/
theorem constraint_regular (p : Point) (hp : p ∈ UnitSphere) :
    deriv (fun t : ℝ => constraint (p + t • p)) 0 = 2 := by
  rw [constraint_directional_deriv]
  calc
    differentialG p p = 2 * constraint p := by unfold differentialG constraint; ring
    _ = 2 := by rw [(unitSphere_iff p).mp hp]; norm_num

/-- 乘子条件使用实际方向导，对所有方向成立。 -/
def Multiplier (p : Point) (lam : ℝ) : Prop :=
  ∀ v : Point, deriv (fun t : ℝ => objective (p + t • v)) 0 =
    lam * deriv (fun t : ℝ => constraint (p + t • v)) 0

theorem multiplier_iff (p : Point) (lam : ℝ) :
    Multiplier p lam ↔
      (4 - lam) * p 0 + 2 * p 1 = 0 ∧
      2 * p 0 + (4 - lam) * p 1 = 0 ∧ (1 - lam) * p 2 = 0 := by
  simp only [Multiplier, objective_directional_deriv, constraint_directional_deriv]
  constructor
  · intro h
    have h0 := h (vec 1 0 0)
    have h1 := h (vec 0 1 0)
    have h2 := h (vec 0 0 1)
    simp [differentialF, differentialG] at h0 h1 h2
    exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2]⟩
  · rintro ⟨h0, h1, h2⟩ v
    apply sub_eq_zero.mp
    calc
      differentialF p v - lam * differentialG p v =
          2 * (((4 - lam) * p 0 + 2 * p 1) * v 0) +
          2 * ((2 * p 0 + (4 - lam) * p 1) * v 1) +
          2 * (((1 - lam) * p 2) * v 2) := by
        unfold differentialF differentialG
        ring
      _ = 0 := by rw [h0, h1, h2]; ring

def A : Matrix (Fin 3) (Fin 3) ℝ := !![4, 2, 0; 2, 4, 0; 0, 0, 1]

/-- 乘子三方程与实际矩阵的特征向量方程完全等价。 -/
theorem multiplier_iff_eigen_equation (p : Point) (lam : ℝ) :
    Multiplier p lam ↔ A *ᵥ (fun i => p i) = lam • (fun i => p i) := by
  rw [multiplier_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    all_goals nlinarith only [h0, h1, h2]
  · intro h
    have h0 := congrArg (fun v : Fin 3 → ℝ => v 0) h
    have h1 := congrArg (fun v : Fin 3 → ℝ => v 1) h
    have h2 := congrArg (fun v : Fin 3 → ℝ => v 2) h
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    exact ⟨by nlinarith only [h0], by nlinarith only [h1], by nlinarith only [h2]⟩

theorem multiplier_candidates (p : Point) (hp : p ∈ UnitSphere) (lam : ℝ)
    (hm : Multiplier p lam) : lam = 6 ∨ lam = 2 ∨ lam = 1 := by
  rcases (multiplier_iff p lam).mp hm with ⟨h0, h1, h2⟩
  by_cases h6 : lam = 6
  · exact Or.inl h6
  by_cases he2 : lam = 2
  · exact Or.inr (Or.inl he2)
  by_cases he1 : lam = 1
  · exact Or.inr (Or.inr he1)
  have hsum : (6 - lam) * (p 0 + p 1) = 0 := by nlinarith only [h0, h1]
  have hdiff : (2 - lam) * (p 0 - p 1) = 0 := by nlinarith only [h0, h1]
  have hs := (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr (Ne.symm h6))
  have hd := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Ne.symm he2))
  have hz := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm he1))
  have hx : p 0 = 0 := by linarith only [hs, hd]
  have hy : p 1 = 0 := by linarith only [hs, hd]
  have hc := (unitSphere_iff p).mp hp
  simp [constraint, hx, hy, hz] at hc

theorem multiplier_value (p : Point) (hp : p ∈ UnitSphere) (lam : ℝ)
    (hm : Multiplier p lam) : objective p = lam := by
  rcases (multiplier_iff p lam).mp hm with ⟨h0, h1, h2⟩
  calc
    objective p = lam * constraint p := by
      apply sub_eq_zero.mp
      calc
        objective p - lam * constraint p =
            ((4 - lam) * p 0 + 2 * p 1) * p 0 +
            (2 * p 0 + (4 - lam) * p 1) * p 1 +
            ((1 - lam) * p 2) * p 2 := by
          unfold objective constraint
          ring
        _ = 0 := by rw [h0, h1, h2]; ring
    _ = lam := by rw [(unitSphere_iff p).mp hp]; ring

/-- 独立的全局下界证书；不使用任何乘子候选结论。 -/
theorem lower_gap (p : Point) :
    objective p - constraint p = 2 * (p 0 + p 1) ^ 2 + (p 0) ^ 2 + (p 1) ^ 2 := by
  unfold objective constraint
  ring

/-- 独立的全局上界证书。 -/
theorem upper_gap (p : Point) :
    6 * constraint p - objective p = 2 * (p 0 - p 1) ^ 2 + 5 * (p 2) ^ 2 := by
  unfold objective constraint
  ring

theorem global_bounds (p : Point) (hp : p ∈ UnitSphere) :
    1 ≤ objective p ∧ objective p ≤ 6 := by
  have hg := (unitSphere_iff p).mp hp
  constructor
  · nlinarith only [hg, lower_gap p, sq_nonneg (p 0 + p 1),
      sq_nonneg (p 0), sq_nonneg (p 1)]
  · nlinarith only [hg, upper_gap p, sq_nonneg (p 0 - p 1), sq_nonneg (p 2)]

/-- 全部下界等号条件；在单位球上也就是 z 轴的正负两个单位方向。 -/
theorem minimum_eq_iff (p : Point) (hp : p ∈ UnitSphere) :
    objective p = 1 ↔ p 0 = 0 ∧ p 1 = 0 := by
  have hg := (unitSphere_iff p).mp hp
  have hl := lower_gap p
  constructor
  · intro h
    have hx : (p 0) ^ 2 = 0 := by
      nlinarith only [hg, hl, h, sq_nonneg (p 0 + p 1), sq_nonneg (p 0), sq_nonneg (p 1)]
    have hy : (p 1) ^ 2 = 0 := by
      nlinarith only [hg, hl, h, sq_nonneg (p 0 + p 1), sq_nonneg (p 0), sq_nonneg (p 1)]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩
  · rintro ⟨hx, hy⟩
    simp [hx, hy] at hl
    linarith only [hg, hl]

/-- 全部上界等号条件；单位球上为 ±(1,1,0)/√2。 -/
theorem maximum_eq_iff (p : Point) (hp : p ∈ UnitSphere) :
    objective p = 6 ↔ p 0 = p 1 ∧ p 2 = 0 := by
  have hg := (unitSphere_iff p).mp hp
  have hu := upper_gap p
  constructor
  · intro h
    have hd : (p 0 - p 1) ^ 2 = 0 := by
      nlinarith only [hg, hu, h, sq_nonneg (p 0 - p 1), sq_nonneg (p 2)]
    have hz : (p 2) ^ 2 = 0 := by
      nlinarith only [hg, hu, h, sq_nonneg (p 0 - p 1), sq_nonneg (p 2)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hd), sq_eq_zero_iff.mp hz⟩
  · rintro ⟨hxy, hz⟩
    simp [hxy, hz] at hu
    linarith only [hg, hu]

/-- 本题每个全局极值点都满足对应的真实方向导乘子方程。 -/
theorem extrema_satisfy_multiplier (p : Point) (hp : p ∈ UnitSphere) :
    (objective p = 6 → Multiplier p 6) ∧ (objective p = 1 → Multiplier p 1) := by
  constructor
  · intro h
    rcases (maximum_eq_iff p hp).mp h with ⟨hxy, hz⟩
    apply (multiplier_iff p 6).mpr
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hxy, hz]
  · intro h
    rcases (minimum_eq_iff p hp).mp h with ⟨hx, hy⟩
    apply (multiplier_iff p 1).mpr
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hx, hy]

def r : ℝ := 1 / Real.sqrt 2
theorem r_sq : r ^ 2 = (1 / 2 : ℝ) := by
  unfold r
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

def maximumDirection : Point := vec r r 0
def middleDirection : Point := vec r (-r) 0
def minimumDirection : Point := vec 0 0 1

theorem directions_on_unitSphere :
    maximumDirection ∈ UnitSphere ∧ middleDirection ∈ UnitSphere ∧
      minimumDirection ∈ UnitSphere := by
  refine ⟨?_, ?_, ?_⟩
  all_goals apply (unitSphere_iff _).mpr
  all_goals norm_num [constraint, maximumDirection, middleDirection, minimumDirection, r_sq]

theorem directions_attain : objective maximumDirection = 6 ∧
    objective middleDirection = 2 ∧ objective minimumDirection = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [objective, maximumDirection]
    nlinarith only [r_sq]
  · simp [objective, middleDirection]
    nlinarith only [r_sq]
  · norm_num [objective, minimumDirection]

theorem directions_are_multipliers : Multiplier maximumDirection 6 ∧
    Multiplier middleDirection 2 ∧ Multiplier minimumDirection 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [multiplier_iff]
  all_goals norm_num [maximumDirection, middleDirection, minimumDirection]

/-- 真正全局极值的集合序刻画：界和达到分别已经证明。 -/
theorem actual_global_extrema :
    IsLeast (objective '' UnitSphere) 1 ∧ IsGreatest (objective '' UnitSphere) 6 := by
  constructor
  · refine ⟨⟨minimumDirection, directions_on_unitSphere.2.2, directions_attain.2.2⟩, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    exact (global_bounds p hp).1
  · refine ⟨⟨maximumDirection, directions_on_unitSphere.1, directions_attain.1⟩, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    exact (global_bounds p hp).2

end
end SpectralExample.Example12

#print axioms SpectralExample.Example12.unitSphere_iff
#print axioms SpectralExample.Example12.objective_line_hasDerivAt
#print axioms SpectralExample.Example12.constraint_line_hasDerivAt
#print axioms SpectralExample.Example12.constraint_regular
#print axioms SpectralExample.Example12.multiplier_iff
#print axioms SpectralExample.Example12.multiplier_iff_eigen_equation
#print axioms SpectralExample.Example12.multiplier_candidates
#print axioms SpectralExample.Example12.multiplier_value
#print axioms SpectralExample.Example12.lower_gap
#print axioms SpectralExample.Example12.upper_gap
#print axioms SpectralExample.Example12.global_bounds
#print axioms SpectralExample.Example12.minimum_eq_iff
#print axioms SpectralExample.Example12.maximum_eq_iff
#print axioms SpectralExample.Example12.extrema_satisfy_multiplier
#print axioms SpectralExample.Example12.directions_on_unitSphere
#print axioms SpectralExample.Example12.directions_attain
#print axioms SpectralExample.Example12.directions_are_multipliers
#print axioms SpectralExample.Example12.actual_global_extrema
