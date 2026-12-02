import Diag43
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! 例 4.5：复 ℓ² 上的单边右移及其 Hilbert 伴随。索引从零开始。 -/
namespace SpectralExample.Example45
open SpectralExample.Diag43
noncomputable section

private def prepend (x : H) : ℕ → ℂ
  | 0 => 0
  | n+1 => x n

private theorem ppos : 0 < (2:ENNReal).toReal := by norm_num

private def shiftVec (x : H) : H := ⟨prepend x, by
  apply memℓp_gen
  apply (summable_nat_add_iff 1).mp
  exact (lp.memℓp x).summable ppos⟩

private theorem shiftVec_norm (x : H) : ‖shiftVec x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow ppos,lp.norm_eq_tsum_rpow ppos]
  have h := ((lp.memℓp (shiftVec x)).summable ppos).tsum_eq_zero_add
  change (∑' n, ‖shiftVec x n‖ ^ (2:ENNReal).toReal) =
    ‖(0:ℂ)‖ ^ (2:ENNReal).toReal + (∑' n, ‖x n‖ ^ (2:ENNReal).toReal) at h
  simp only [norm_zero,Real.zero_rpow ppos.ne',zero_add] at h
  rw [h]

/-- 右移是线性等距嵌入，不在定义里假设满射。 -/
def rightIso : H →ₗᵢ[ℂ] H where
  toFun := shiftVec
  map_add' x y := by
    apply lp.ext;funext n;cases n with
    | zero => change (0:ℂ)=0+0; simp
    | succ n => rfl
  map_smul' c x := by
    apply lp.ext;funext n;cases n with
    | zero => change (0:ℂ)= c • 0; simp
    | succ n => rfl
  norm_map' := shiftVec_norm

def S : H →L[ℂ] H := rightIso.toContinuousLinearMap

theorem S_zero (x : H) : S x 0 = 0 := rfl
theorem S_succ (x : H) (n : ℕ) : S x (n+1) = x n := rfl
theorem right_isometry : Isometry S := rightIso.isometry

theorem S_single (n : ℕ) (a : ℂ) :
    S (lp.single 2 n a) = lp.single 2 (n+1) a := by
  apply lp.ext;funext i
  cases i with
  | zero => simp [S_zero,lp.single_apply]
  | succ i =>
    rw [S_succ]
    by_cases h : i=n
    · subst i; simp
    · simp [lp.single_apply,h]

/-- 用第 n 个标准基向量测试伴随定义，直接读出伴随的第 n 项。 -/
theorem adjoint_apply (y : H) (n : ℕ) :
    (ContinuousLinearMap.adjoint S) y n = y (n+1) := by
  have h := S.adjoint_inner_right (lp.single 2 n (1:ℂ)) y
  simpa only [S_single,lp.inner_single_left,RCLike.inner_apply,map_one,mul_one,one_mul] using h

theorem adjoint_right (x : H) : (ContinuousLinearMap.adjoint S) (S x) = x := by
  apply lp.ext;funext n;rw [adjoint_apply,S_succ]

theorem adjoint_comp_right :
    (ContinuousLinearMap.adjoint S).comp S = ContinuousLinearMap.id ℂ H := by
  apply ContinuousLinearMap.ext; exact adjoint_right

theorem right_adjoint_zero (x : H) : S ((ContinuousLinearMap.adjoint S) x) 0 = 0 :=
  S_zero _

theorem right_adjoint_succ (x : H) (n : ℕ) :
    S ((ContinuousLinearMap.adjoint S) x) (n+1) = x (n+1) := by rw [S_succ,adjoint_apply]

theorem right_adjoint_fixed (y : H) : S ((ContinuousLinearMap.adjoint S) y) = y ↔ y 0 = 0 := by
  constructor
  · intro h; exact (congrArg (fun z : H => z 0) h).symm
  · intro h
    apply lp.ext; funext n; cases n with
    | zero => exact h.symm
    | succ n => exact right_adjoint_succ y n

theorem right_range : Set.range S = {y : H | y 0 = 0} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩;exact S_zero x
  · intro h
    exact ⟨(ContinuousLinearMap.adjoint S) y,(right_adjoint_fixed y).mpr h⟩

theorem closed_range : IsClosed (Set.range S) := right_isometry.isClosedEmbedding.isClosed_range

theorem not_surjective : ¬ Function.Surjective S := by
  intro h
  rcases h (lp.single 2 0 (1:ℂ)) with ⟨x,hx⟩
  have he := congrArg (fun z : H => z 0) hx
  change S x 0 = (lp.single 2 0 (1:ℂ) : H) 0 at he
  simp [S_zero] at he

theorem right_comp_adjoint_ne_id :
    S.comp (ContinuousLinearMap.adjoint S) ≠ ContinuousLinearMap.id ℂ H := by
  intro h
  apply not_surjective
  intro y
  exact ⟨(ContinuousLinearMap.adjoint S) y, congrArg (fun A : H →L[ℂ] H => A y) h⟩

def compressed : H →L[ℂ] H := (ContinuousLinearMap.adjoint S).comp (T.comp S)

theorem compressed_apply (x : H) (n : ℕ) :
    compressed x n = (weight (n+1):ℂ) * x n := by
  change (ContinuousLinearMap.adjoint S) (T (S x)) n = _
  rw [adjoint_apply,T_apply,S_succ]

private theorem weight_succ_ne_one (n : ℕ) : (weight (n+1):ℂ) ≠ 1 := by
  have h : weight (n+1) < 1 := by
    unfold weight
    apply (div_lt_iff₀ (by positivity)).mpr
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact_mod_cast h.ne

theorem compressed_fixed_iff (x : H) : compressed x = x ↔ x = 0 := by
  constructor
  · intro h
    apply lp.ext;funext n
    have hn := congrArg (fun z : H => z n) h
    change compressed x n = x n at hn
    rw [compressed_apply] at hn
    have hz : ((weight (n+1):ℂ)-1)*x n = 0 := by rw [sub_mul,one_mul,hn,sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (weight_succ_ne_one n))
  · rintro rfl; exact map_zero _

theorem original_has_one : Module.End.HasEigenvalue T.toLinearMap (1:ℂ) := by
  let e : H := lp.single 2 0 (1:ℂ)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=e)
  constructor
  · rw [Module.End.mem_eigenspace_iff,one_smul]
    apply lp.ext;funext n
    change T e n = e n
    rw [T_apply]
    by_cases h : n=0
    · subst n;norm_num [weight]
    · simp [e,lp.single_apply,h]
  · intro h
    have he := congrArg (fun z : H => z 0) h
    change (lp.single 2 0 (1:ℂ) : H) 0 = 0 at he
    simp at he

theorem compressed_loses_one : ¬ Module.End.HasEigenvalue compressed.toLinearMap (1:ℂ) := by
  intro h
  obtain ⟨x,hx⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
  have hfix : compressed x = x := by simpa only [one_smul] using hx.apply_eq_smul
  exact hx.2 ((compressed_fixed_iff x).mp hfix)

end
end SpectralExample.Example45
#print axioms SpectralExample.Example45.S_zero
#print axioms SpectralExample.Example45.S_succ
#print axioms SpectralExample.Example45.right_isometry
#print axioms SpectralExample.Example45.S_single
#print axioms SpectralExample.Example45.adjoint_apply
#print axioms SpectralExample.Example45.adjoint_right
#print axioms SpectralExample.Example45.adjoint_comp_right
#print axioms SpectralExample.Example45.right_adjoint_zero
#print axioms SpectralExample.Example45.right_adjoint_succ
#print axioms SpectralExample.Example45.right_adjoint_fixed
#print axioms SpectralExample.Example45.right_range
#print axioms SpectralExample.Example45.closed_range
#print axioms SpectralExample.Example45.not_surjective
#print axioms SpectralExample.Example45.right_comp_adjoint_ne_id
#print axioms SpectralExample.Example45.compressed_apply
#print axioms SpectralExample.Example45.compressed_fixed_iff
#print axioms SpectralExample.Example45.original_has_one
#print axioms SpectralExample.Example45.compressed_loses_one
