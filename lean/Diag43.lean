import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! 例 4.3：复 ℓ² 上的有界对角乘子，以及对角元为 1/(n+1) 的算子与有限截断。 -/
namespace SpectralExample.Diag43
noncomputable section
abbrev H := lp (fun _ : ℕ => ℂ) 2

private theorem hp : 0 < (2:ENNReal).toReal := by norm_num

private theorem partial_bound (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (x : H) (s : Finset ℕ) :
    ∑ i ∈ s, ‖a i * x i‖ ^ (2:ENNReal).toReal ≤ (C * ‖x‖) ^ (2:ENNReal).toReal := by
  have h0 := lp.sum_rpow_le_norm_rpow hp x s
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h0 ⊢
  calc
    _ ≤ ∑ i ∈ s, C^2 * ‖x i‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [ha i, norm_nonneg (a i)] ) (sq_nonneg _)
    _ = C^2 * ∑ i ∈ s, ‖x i‖^2 := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h0 (sq_nonneg _)

private def multVec (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (x : H) : H :=
  ⟨fun n => a n * x n, memℓp_gen' (partial_bound a C hC ha x)⟩

def multiplier (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := multVec a C hC ha
      map_add' := by
        intro x y
        apply lp.ext; funext n
        change a n * (x n+y n) = a n*x n+a n*y n
        ring
      map_smul' := by
        intro k x
        apply lp.ext; funext n
        change a n * (k*x n) = k*(a n*x n)
        ring } C
    (fun x => lp.norm_le_of_forall_sum_le hp (mul_nonneg hC (norm_nonneg _))
      (partial_bound a C hC ha x))

theorem multiplier_apply (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C)
    (x : H) (n : ℕ) : multiplier a C hC ha x n = a n*x n := rfl

theorem multiplier_norm_le (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) :
    ‖multiplier a C hC ha‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (fun x => lp.norm_le_of_forall_sum_le hp
    (mul_nonneg hC (norm_nonneg _)) (partial_bound a C hC ha x))

def weight (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity
theorem weight_antitone : Antitone weight := by
  intro n m h
  apply one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1)
  exact add_le_add_right (Nat.cast_le.mpr h) 1

theorem weight_le_one (n : ℕ) : weight n ≤ 1 := by
  simpa [weight] using weight_antitone (Nat.zero_le n)

private theorem bound_weight (n : ℕ) : ‖(weight n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos (weight_pos n)]; exact weight_le_one n

def T : H →L[ℂ] H := multiplier (fun n => (weight n : ℂ)) 1 zero_le_one bound_weight
theorem T_apply (x : H) (n : ℕ) : T x n = (weight n : ℂ) * x n := rfl

private theorem bound_head (N n : ℕ) : ‖(if n<N then (weight n : ℂ) else 0)‖ ≤ 1 := by
  split_ifs
  · exact bound_weight _
  · simp

def trunc (N : ℕ) : H →L[ℂ] H :=
  multiplier (fun n => if n<N then (weight n : ℂ) else 0) 1 zero_le_one (bound_head N)
theorem trunc_apply (N : ℕ) (x : H) (n : ℕ) :
    trunc N x n = if n<N then (weight n : ℂ)*x n else 0 := by
  change (if n<N then (weight n : ℂ) else 0)*x n = _
  split_ifs <;> simp

private theorem bound_tail (N n : ℕ) : ‖(if n<N then 0 else (weight n : ℂ))‖ ≤ weight N := by
  split_ifs with h
  · simpa using (weight_pos N).le
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos n)]
    exact weight_antitone (Nat.le_of_not_lt h)

theorem norm_sub_trunc (N : ℕ) : ‖T-trunc N‖ = weight N := by
  apply le_antisymm
  · have he : T-trunc N =
        multiplier (fun n => if n<N then 0 else (weight n:ℂ)) (weight N)
          (weight_pos N).le (bound_tail N) := by
      apply ContinuousLinearMap.ext
      intro x
      apply lp.ext;funext n
      change T x n - trunc N x n = _
      rw [T_apply,trunc_apply,multiplier_apply]
      split_ifs <;> simp
    rw [he];exact multiplier_norm_le _ _ _ _
  · let x : H := lp.single 2 N (1:ℂ)
    have hn : ‖x‖=1 := by simp [x,lp.norm_single (by norm_num : (0:ENNReal)<2)]
    have hc := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) ((T-trunc N) x) N
    have ho := (T-trunc N).le_opNorm x
    rw [hn,mul_one] at ho
    apply le_trans _ ho
    change ‖T x N-trunc N x N‖ ≤ _ at hc
    simpa [T_apply,trunc_apply,x,lp.single_apply_self,Complex.norm_real,
      abs_of_pos (weight_pos N)] using hc

theorem T_selfadjoint : ContinuousLinearMap.adjoint T = T := by
  apply ((ContinuousLinearMap.eq_adjoint_iff T T).mpr _).symm
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr;intro n
  simp [T_apply,RCLike.inner_apply,mul_comm,mul_left_comm,mul_assoc]

end
end SpectralExample.Diag43
#print axioms SpectralExample.Diag43.multiplier_apply
#print axioms SpectralExample.Diag43.multiplier_norm_le
#print axioms SpectralExample.Diag43.weight_pos
#print axioms SpectralExample.Diag43.weight_antitone
#print axioms SpectralExample.Diag43.weight_le_one
#print axioms SpectralExample.Diag43.T_apply
#print axioms SpectralExample.Diag43.trunc_apply
#print axioms SpectralExample.Diag43.norm_sub_trunc
#print axioms SpectralExample.Diag43.T_selfadjoint
