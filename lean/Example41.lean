import HeadRotation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# 例 4.1：真实 ℓ² 上的有限秩算子及其全部二次型等值集

H 是自然数索引的实 lp(2)，不是二维空间或有限支持序列的替代。
索引 0、1 对应讲义的第 1、2 个坐标。
T、diagonal 由连续坐标泛函与连续单点嵌入构造，因此是真实有界线性算子。
证明实际伴随 U* 等于 U 的逆，并在整个 H 上证明 U*TU=diagonal。
每个实水平 c 的整个等值集由 IsometryEquiv 对应，所有平方可和尾项均保留。
-/

namespace SpectralExample.Example41

open SpectralExample.HeadRotation
open scoped InnerProductSpace

noncomputable section

/-- 第 n 个坐标是与第 n 个单位向量的内积，故为连续线性泛函。 -/
def coefficient (n : ℕ) : H →L[ℝ] ℝ :=
  innerSL ℝ (lp.single 2 n (1 : ℝ))

@[simp] theorem coefficient_apply (n : ℕ) (x : H) : coefficient n x = x n := by
  simp [coefficient, innerSL_apply, lp.inner_single_left, RCLike.inner_apply]

def injectCoordinate (n : ℕ) : ℝ →L[ℝ] H :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 n

/-- 前两项按 [[5,2],[2,2]] 作用，所有尾部输出为零的有界线性算子。 -/
def T : H →L[ℝ] H :=
  (injectCoordinate 0).comp ((5 : ℝ) • coefficient 0 + (2 : ℝ) • coefficient 1) +
  (injectCoordinate 1).comp ((2 : ℝ) • coefficient 0 + (2 : ℝ) • coefficient 1)

/-- 对角算子 diag(6,1,0,0,...)，定义于整个真实 ℓ²。 -/
def diagonal : H →L[ℝ] H :=
  (injectCoordinate 0).comp ((6 : ℝ) • coefficient 0) +
  (injectCoordinate 1).comp (coefficient 1)

theorem T_apply (x : H) :
    T x = lp.single 2 0 (5 * x 0 + 2 * x 1) +
      lp.single 2 1 (2 * x 0 + 2 * x 1) := by
  simp only [T, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, coefficient_apply, injectCoordinate,
    lp.singleContinuousLinearMap_apply, smul_eq_mul]

theorem diagonal_apply (x : H) :
    diagonal x = lp.single 2 0 (6 * x 0) + lp.single 2 1 (x 1) := by
  simp only [diagonal, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, coefficient_apply, injectCoordinate,
    lp.singleContinuousLinearMap_apply, smul_eq_mul]

theorem T_apply_zero (x : H) : T x 0 = 5 * x 0 + 2 * x 1 := by
  rw [T_apply]
  simp [lp.coeFn_add]

theorem T_apply_one (x : H) : T x 1 = 2 * x 0 + 2 * x 1 := by
  rw [T_apply]
  simp [lp.coeFn_add]

theorem T_apply_tail (x : H) (n : ℕ) : T x (n + 2) = 0 := by
  rw [T_apply]
  simp [lp.coeFn_add]

theorem diagonal_apply_zero (x : H) : diagonal x 0 = 6 * x 0 := by
  rw [diagonal_apply]
  simp [lp.coeFn_add]

theorem diagonal_apply_one (x : H) : diagonal x 1 = x 1 := by
  rw [diagonal_apply]
  simp [lp.coeFn_add]

theorem diagonal_apply_tail (x : H) (n : ℕ) : diagonal x (n + 2) = 0 := by
  rw [diagonal_apply]
  simp [lp.coeFn_add]

/-- T 的双线性表达式来自真实 ℓ² 内积，而不是另设的形式二次式。 -/
theorem T_inner (x y : H) :
    ⟪T x, y⟫_ℝ = (5 * x 0 + 2 * x 1) * y 0 + (2 * x 0 + 2 * x 1) * y 1 := by
  simp [T_apply, inner_add_left, lp.inner_single_left, RCLike.inner_apply, mul_comm]
  ring

theorem T_inner_symmetric (x y : H) : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
  calc
    _ = ⟪T y, x⟫_ℝ := by rw [T_inner, T_inner]; ring
    _ = _ := real_inner_comm x (T y)

theorem T_adjoint_eq : ContinuousLinearMap.adjoint T = T :=
  ((ContinuousLinearMap.eq_adjoint_iff T T).mpr T_inner_symmetric).symm

theorem T_quadratic (x : H) :
    ⟪T x, x⟫_ℝ = 5 * (x 0) ^ 2 + 4 * x 0 * x 1 + 2 * (x 1) ^ 2 := by
  rw [T_inner]
  ring

theorem diagonal_quadratic (x : H) :
    ⟪diagonal x, x⟫_ℝ = 6 * (x 0) ^ 2 + (x 1) ^ 2 := by
  simp [diagonal_apply, inner_add_left, lp.inner_single_left, RCLike.inner_apply]
  ring

/-- 满射线性等距的逆确实是 Mathlib 定义的 Hilbert 伴随。 -/
theorem U_adjoint_eq_inverse :
    ContinuousLinearMap.adjoint (U : H →L[ℝ] H) = (U.symm : H →L[ℝ] H) :=
  U.adjoint_eq_symm

/-- 逐个自然数坐标证明对角化，包含全部无穷尾项。 -/
theorem inverse_T_U (x : H) : U.symm (T (U x)) = diagonal x := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    simp only [U_symm_apply_zero, T_apply_zero, T_apply_one,
      U_apply_zero, U_apply_one, diagonal_apply_zero]
    calc
      _ = (5 * r ^ 2) * (6 * x 0) := by ring
      _ = _ := by rw [rscale]; ring
  | succ n =>
    cases n with
    | zero =>
      change U.symm (T (U x)) 1 = diagonal x 1
      simp only [U_symm_apply_one, T_apply_zero, T_apply_one,
        U_apply_zero, U_apply_one, diagonal_apply_one]
      calc
        _ = (5 * r ^ 2) * x 1 := by ring
        _ = _ := by rw [rscale]; ring
    | succ n =>
      change U.symm (T (U x)) (n + 2) = diagonal x (n + 2)
      rw [U_symm_apply_tail, T_apply_tail, diagonal_apply_tail]

/-- 真实有界算子等式 U* ∘ T ∘ U = diag(6,1,0,...)。 -/
theorem adjoint_diagonalization :
    (ContinuousLinearMap.adjoint (U : H →L[ℝ] H)).comp
      (T.comp (U : H →L[ℝ] H)) = diagonal := by
  rw [U_adjoint_eq_inverse]
  apply ContinuousLinearMap.ext
  intro x
  exact inverse_T_U x

/-- 对所有 ℓ² 向量成立的二次型换元恒等式。 -/
theorem quadratic_transport (x : H) : ⟪T (U x), U x⟫_ℝ = ⟪diagonal x, x⟫_ℝ := by
  have ht : T (U x) = U (diagonal x) := by
    apply U.symm.injective
    simpa only [LinearIsometryEquiv.symm_apply_apply] using inverse_T_U x
  rw [ht]
  exact U.inner_map_map (diagonal x) x

abbrev OriginalLevel (c : ℝ) := {x : H // ⟪T x, x⟫_ℝ = c}
abbrev DiagonalLevel (c : ℝ) := {x : H // ⟪diagonal x, x⟫_ℝ = c}

/-- 每个实水平的整个等值集之间的保距双射，包含任意平方可和尾部。 -/
def levelIsometry (c : ℝ) : DiagonalLevel c ≃ᵢ OriginalLevel c where
  toFun x := ⟨U x.val, by rw [quadratic_transport, x.property]⟩
  invFun y := ⟨U.symm y.val, by
    rw [← quadratic_transport, LinearIsometryEquiv.apply_symm_apply, y.property]⟩
  left_inv x := by
    apply Subtype.ext
    exact U.symm_apply_apply x.val
  right_inv y := by
    apply Subtype.ext
    exact U.apply_symm_apply y.val
  isometry_toFun := by
    intro x y
    exact U.isometry x.val y.val

theorem levelIsometry_preserves_distance (c : ℝ) (x y : DiagonalLevel c) :
    dist (levelIsometry c x) (levelIsometry c y) = dist x y :=
  (levelIsometry c).dist_eq x y

theorem levelIsometry_preserves_tail (c : ℝ) (x : DiagonalLevel c) (n : ℕ) :
    (levelIsometry c x).val (n + 2) = x.val (n + 2) :=
  U_apply_tail x.val n

/-- 零水平只有头两项被迫为零，平方可和尾项仍然自由。 -/
theorem zero_level_iff (x : H) :
    ⟪diagonal x, x⟫_ℝ = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [diagonal_quadratic]
  constructor
  · intro h
    have h0 : (x 0) ^ 2 = 0 := by
      nlinarith only [h, sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : (x 1) ^ 2 = 0 := by
      nlinarith only [h, sq_nonneg (x 0), sq_nonneg (x 1)]
    exact ⟨sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    norm_num

/-- 每个负水平的两种坐标表示都为空。 -/
theorem negative_levels_empty (c : ℝ) (hc : c < 0) :
    IsEmpty (DiagonalLevel c) ∧ IsEmpty (OriginalLevel c) := by
  have hd : ∀ x : DiagonalLevel c, False := by
    intro x
    have h := x.property
    rw [diagonal_quadratic] at h
    nlinarith only [hc, h, sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
  exact ⟨⟨hd⟩, ⟨fun x => hd ((levelIsometry c).symm x)⟩⟩

/-- 每个正水平都有真实 ℓ² 见证，并由保距同构得到原始水平的见证。 -/
theorem positive_levels_nonempty (c : ℝ) (hc : 0 < c) :
    Nonempty (DiagonalLevel c) ∧ Nonempty (OriginalLevel c) := by
  let x : H := lp.single 2 1 (Real.sqrt c)
  have hx : ⟪diagonal x, x⟫_ℝ = c := by
    rw [diagonal_quadratic]
    simp [x, lp.single_apply, Real.sq_sqrt (le_of_lt hc)]
  let z : DiagonalLevel c := ⟨x, hx⟩
  exact ⟨⟨z⟩, ⟨levelIsometry c z⟩⟩

end
end SpectralExample.Example41

#print axioms SpectralExample.Example41.T_apply
#print axioms SpectralExample.Example41.diagonal_apply
#print axioms SpectralExample.Example41.T_adjoint_eq
#print axioms SpectralExample.Example41.T_quadratic
#print axioms SpectralExample.Example41.diagonal_quadratic
#print axioms SpectralExample.Example41.U_adjoint_eq_inverse
#print axioms SpectralExample.Example41.inverse_T_U
#print axioms SpectralExample.Example41.adjoint_diagonalization
#print axioms SpectralExample.Example41.quadratic_transport
#print axioms SpectralExample.Example41.levelIsometry
#print axioms SpectralExample.Example41.levelIsometry_preserves_distance
#print axioms SpectralExample.Example41.levelIsometry_preserves_tail
#print axioms SpectralExample.Example41.zero_level_iff
#print axioms SpectralExample.Example41.negative_levels_empty
#print axioms SpectralExample.Example41.positive_levels_nonempty
