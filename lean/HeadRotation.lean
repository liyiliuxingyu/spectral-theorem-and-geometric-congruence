import Example21
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# 例4.1：真实自然数 ℓ² 上仅旋转前两项的线性等距同构

空间采用 Mathlib 的 lp (fun _ : ℕ => ℝ) 2，保持其真实的 ℓ² 范数和距离。
lp.single 的有限项修正保证所有中间对象仍在同一个全空间中。
没有把问题改成 ℝ² 与一个未指定的抽象尾空间的积。
-/
namespace SpectralExample.HeadRotation

noncomputable section

abbrev H := lp (fun _ : ℕ => ℝ) (2 : ENNReal)
def r : ℝ := SpectralExample.Example21.r

theorem r_sq : r ^ 2 = 1 / 5 := SpectralExample.Example21.normalization_sq
theorem rscale : 5 * r ^ 2 = 1 := by rw [r_sq]; norm_num

/-- 用两个单点序列替换头两项；类型本身已保证平方可和。 -/
def modifyHead (a b : ℝ) (x : H) : H :=
  x + lp.single 2 0 (a - x 0) + lp.single 2 1 (b - x 1)

theorem modifyHead_apply_zero (a b : ℝ) (x : H) : modifyHead a b x 0 = a := by
  simp [modifyHead, lp.single_apply]

theorem modifyHead_apply_one (a b : ℝ) (x : H) : modifyHead a b x 1 = b := by
  simp [modifyHead, lp.single_apply]

theorem modifyHead_apply_of_ne (a b : ℝ) (x : H) (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    modifyHead a b x n = x n := by
  simp [modifyHead, lp.single_apply, h0, h1]

def forward (x : H) : H :=
  modifyHead (r * (2 * x 0 - x 1)) (r * (x 0 + 2 * x 1)) x

def backward (x : H) : H :=
  modifyHead (r * (2 * x 0 + x 1)) (r * (-x 0 + 2 * x 1)) x

theorem forward_apply_zero (x : H) : forward x 0 = r * (2 * x 0 - x 1) :=
  modifyHead_apply_zero _ _ _

theorem forward_apply_one (x : H) : forward x 1 = r * (x 0 + 2 * x 1) :=
  modifyHead_apply_one _ _ _

theorem forward_apply_of_ne (x : H) (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    forward x n = x n :=
  modifyHead_apply_of_ne _ _ _ n h0 h1

theorem backward_apply_zero (x : H) : backward x 0 = r * (2 * x 0 + x 1) :=
  modifyHead_apply_zero _ _ _

theorem backward_apply_one (x : H) : backward x 1 = r * (-x 0 + 2 * x 1) :=
  modifyHead_apply_one _ _ _

theorem backward_apply_of_ne (x : H) (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    backward x n = x n :=
  modifyHead_apply_of_ne _ _ _ n h0 h1

theorem backward_forward (x : H) : backward (forward x) = x := by
  apply lp.ext
  funext n
  by_cases h0 : n = 0
  · subst n
    rw [backward_apply_zero, forward_apply_zero, forward_apply_one]
    calc
      _ = (5 * r ^ 2) * x 0 := by ring
      _ = x 0 := by rw [rscale]; ring
  · by_cases h1 : n = 1
    · subst n
      rw [backward_apply_one, forward_apply_zero, forward_apply_one]
      calc
        _ = (5 * r ^ 2) * x 1 := by ring
        _ = x 1 := by rw [rscale]; ring
    · rw [backward_apply_of_ne _ n h0 h1, forward_apply_of_ne _ n h0 h1]

theorem forward_backward (x : H) : forward (backward x) = x := by
  apply lp.ext
  funext n
  by_cases h0 : n = 0
  · subst n
    rw [forward_apply_zero, backward_apply_zero, backward_apply_one]
    calc
      _ = (5 * r ^ 2) * x 0 := by ring
      _ = x 0 := by rw [rscale]; ring
  · by_cases h1 : n = 1
    · subst n
      rw [forward_apply_one, backward_apply_zero, backward_apply_one]
      calc
        _ = (5 * r ^ 2) * x 1 := by ring
        _ = x 1 := by rw [rscale]; ring
    · rw [forward_apply_of_ne _ n h0 h1, backward_apply_of_ne _ n h0 h1]

/-- 仅改变两个坐标时，内积变化由这两项的精确差额给出。 -/
theorem modifyHead_inner (a b c d : ℝ) (x y : H) :
    @inner ℝ H _ (modifyHead a b x) (modifyHead c d y) =
      @inner ℝ H _ x y + a * c + b * d - x 0 * y 0 - x 1 * y 1 := by
  simp [modifyHead, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, lp.inner_single_left,
    lp.inner_single_right, RCLike.inner_apply, lp.single_apply]
  ring

theorem forward_inner (x y : H) :
    @inner ℝ H _ (forward x) (forward y) = @inner ℝ H _ x y := by
  rw [forward, forward, modifyHead_inner]
  calc
    _ = @inner ℝ H _ x y + (5 * r ^ 2 - 1) * (x 0 * y 0 + x 1 * y 1) := by ring
    _ = @inner ℝ H _ x y := by rw [rscale]; ring

theorem forward_norm (x : H) : ‖forward x‖ = ‖x‖ := by
  calc
    _ = Real.sqrt (@inner ℝ H _ (forward x) (forward x)) := norm_eq_sqrt_real_inner _
    _ = Real.sqrt (@inner ℝ H _ x x) := by rw [forward_inner]
    _ = ‖x‖ := (norm_eq_sqrt_real_inner x).symm

theorem forward_add (x y : H) : forward (x + y) = forward x + forward y := by
  apply lp.ext
  funext n
  by_cases h0 : n = 0
  · subst n
    simp only [forward_apply_zero, lp.coeFn_add, Pi.add_apply]
    ring
  · by_cases h1 : n = 1
    · subst n
      simp only [forward_apply_one, lp.coeFn_add, Pi.add_apply]
      ring
    · simp [forward_apply_of_ne, h0, h1]

theorem forward_smul (a : ℝ) (x : H) : forward (a • x) = a • forward x := by
  apply lp.ext
  funext n
  by_cases h0 : n = 0
  · subst n
    simp only [forward_apply_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · by_cases h1 : n = 1
    · subst n
      simp only [forward_apply_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [forward_apply_of_ne, h0, h1]

/-- 整个真实ℓ²上的满射线性等距同构。 -/
def U : H ≃ₗᵢ[ℝ] H where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward
  map_add' := forward_add
  map_smul' := forward_smul
  norm_map' := forward_norm

theorem U_apply_zero (x : H) : U x 0 = r * (2 * x 0 - x 1) := forward_apply_zero x
theorem U_apply_one (x : H) : U x 1 = r * (x 0 + 2 * x 1) := forward_apply_one x

theorem U_apply_of_ne (x : H) (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) : U x n = x n :=
  forward_apply_of_ne x n h0 h1

theorem U_apply_tail (x : H) (n : ℕ) : U x (n + 2) = x (n + 2) := by
  apply U_apply_of_ne
  · exact Nat.ne_of_gt (Nat.zero_lt_succ (n + 1))
  · exact Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ n))

theorem U_symm_apply_zero (x : H) : U.symm x 0 = r * (2 * x 0 + x 1) := backward_apply_zero x
theorem U_symm_apply_one (x : H) : U.symm x 1 = r * (-x 0 + 2 * x 1) := backward_apply_one x

theorem U_symm_apply_of_ne (x : H) (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    U.symm x n = x n := backward_apply_of_ne x n h0 h1

theorem U_symm_apply_tail (x : H) (n : ℕ) : U.symm x (n + 2) = x (n + 2) := by
  apply U_symm_apply_of_ne
  · exact Nat.ne_of_gt (Nat.zero_lt_succ (n + 1))
  · exact Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ n))

theorem U_left_inverse (x : H) : U.symm (U x) = x := U.symm_apply_apply x
theorem U_right_inverse (x : H) : U (U.symm x) = x := U.apply_symm_apply x
theorem U_preserves_distance (x y : H) : dist (U x) (U y) = dist x y := U.dist_map x y
theorem U_preserves_inner (x y : H) : @inner ℝ H _ (U x) (U y) = @inner ℝ H _ x y := forward_inner x y

end
end SpectralExample.HeadRotation

#print axioms SpectralExample.HeadRotation.modifyHead_apply_zero
#print axioms SpectralExample.HeadRotation.modifyHead_apply_one
#print axioms SpectralExample.HeadRotation.modifyHead_apply_of_ne
#print axioms SpectralExample.HeadRotation.backward_forward
#print axioms SpectralExample.HeadRotation.forward_backward
#print axioms SpectralExample.HeadRotation.modifyHead_inner
#print axioms SpectralExample.HeadRotation.forward_inner
#print axioms SpectralExample.HeadRotation.forward_norm
#print axioms SpectralExample.HeadRotation.U_apply_zero
#print axioms SpectralExample.HeadRotation.U_apply_one
#print axioms SpectralExample.HeadRotation.U_apply_tail
#print axioms SpectralExample.HeadRotation.U_symm_apply_zero
#print axioms SpectralExample.HeadRotation.U_symm_apply_one
#print axioms SpectralExample.HeadRotation.U_symm_apply_tail
#print axioms SpectralExample.HeadRotation.U_left_inverse
#print axioms SpectralExample.HeadRotation.U_right_inverse
#print axioms SpectralExample.HeadRotation.U_preserves_distance
#print axioms SpectralExample.HeadRotation.U_preserves_inner
