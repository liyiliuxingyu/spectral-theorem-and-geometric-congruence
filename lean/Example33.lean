import Example21
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases

/-!
# 例 3.3：把标准椭圆移到斜椭圆的全部正交矩阵

Q 的归一化系数直接复用例2.1的真实 1/√5。
先对任意实矩阵完整刻画 D 的正交稳定子，再令 V=QᵀU，
得到全部解 Q diag(ε₁,ε₂)。四个候选被逐一证明互不相同，
行列式为1的恰是 Q、-Q，其余两个行列式为-1。
-/
open scoped Matrix

namespace SpectralExample.Example33

noncomputable section

abbrev RealMatrix := Matrix (Fin 2) (Fin 2) ℝ

def r : ℝ := SpectralExample.Example21.r
def Q : RealMatrix := !![2 * r, -r; r, 2 * r]
def D : RealMatrix := !![6, 0; 0, 1]
def A : RealMatrix := !![5, 2; 2, 2]
def signedDiagonal (e f : ℝ) : RealMatrix := !![e, 0; 0, f]
def Sign (e : ℝ) : Prop := e = 1 ∨ e = -1
def relative (U : RealMatrix) : RealMatrix := Q.transpose * U

/-- 四组符号按两种旋转、两种反射的次序排列。 -/
def signPair (k : Fin 4) : ℝ × ℝ := ![(1, 1), (-1, -1), (1, -1), (-1, 1)] k
def candidate (k : Fin 4) : RealMatrix := Q * signedDiagonal (signPair k).1 (signPair k).2

theorem r_sq : r ^ 2 = 1 / 5 := SpectralExample.Example21.normalization_sq

theorem Q_formula : Q = (1 / Real.sqrt (5 : ℝ)) • (!![2, -1; 1, 2] : RealMatrix) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, r, SpectralExample.Example21.r, smul_eq_mul, mul_comm]

theorem Q_orthogonal : Q.transpose * Q = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    nlinarith only [r_sq]

theorem Q_right_orthogonal : Q * Q.transpose = 1 :=
  Matrix.mul_eq_one_comm.mp Q_orthogonal

theorem Q_det : Q.det = 1 := by
  calc
    _ = 5 * r ^ 2 := by simp [Matrix.det_fin_two, Q]; ring
    _ = 1 := by rw [r_sq]; norm_num

theorem Q_conjugates : Q * D * Q.transpose = A := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, D, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    nlinarith only [r_sq]

theorem Q_diagonalizes : Q.transpose * A * Q = D := by
  calc
    _ = (Q.transpose * Q) * D * (Q.transpose * Q) := by
      rw [← Q_conjugates]
      simp only [Matrix.mul_assoc]
    _ = D := by rw [Q_orthogonal]; simp

private theorem square_one_roots (x : ℝ) :
    x ^ 2 = 1 ↔ Sign x := by
  constructor
  · intro h
    have hf : (x - 1) * (x + 1) = 0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hf with hp | hn
    · exact Or.inl (by linarith only [hp])
    · exact Or.inr (by linarith only [hn])
  · rintro (rfl | rfl) <;> norm_num

theorem signedDiagonal_orthogonal (e f : ℝ) (he : Sign e) (hf : Sign f) :
    (signedDiagonal e f).transpose * signedDiagonal e f = 1 := by
  have he2 := (square_one_roots e).mpr he
  have hf2 := (square_one_roots f).mpr hf
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    nlinarith only [he2, hf2]

theorem signedDiagonal_fixes (e f : ℝ) (he : Sign e) (hf : Sign f) :
    signedDiagonal e f * D * (signedDiagonal e f).transpose = D := by
  have he2 := (square_one_roots e).mpr he
  have hf2 := (square_one_roots f).mpr hf
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedDiagonal, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    nlinarith only [he2, hf2]

/-- D的全部正交稳定子：不同特征值强迫两个非对角项都为零。 -/
theorem diagonal_stabilizer_iff (V : RealMatrix) :
    (V.transpose * V = 1 ∧ V * D * V.transpose = D) ↔
    ∃ e f : ℝ, Sign e ∧ Sign f ∧ V = signedDiagonal e f := by
  constructor
  · rintro ⟨hV, hfix⟩
    have hcomm : V * D = D * V := by
      calc
        _ = (V * D * V.transpose) * V := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]
        _ = D * V := by rw [hfix]
    have h01 := congrArg (fun M : RealMatrix => M 0 1) hcomm
    have h10 := congrArg (fun M : RealMatrix => M 1 0) hcomm
    simp [D, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    have hz01 : V 0 1 = 0 := by linarith only [h01]
    have hz10 : V 1 0 = 0 := by linarith only [h10]
    have h00 := congrArg (fun M : RealMatrix => M 0 0) hV
    have h11 := congrArg (fun M : RealMatrix => M 1 1) hV
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hz01, hz10] at h00 h11
    have he2 : (V 0 0) ^ 2 = 1 := by nlinarith only [h00]
    have hf2 : (V 1 1) ^ 2 = 1 := by nlinarith only [h11]
    refine ⟨V 0 0, V 1 1, (square_one_roots _).mp he2, (square_one_roots _).mp hf2, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [signedDiagonal, hz01, hz10]
  · rintro ⟨e, f, he, hf, rfl⟩
    exact ⟨signedDiagonal_orthogonal e f he hf, signedDiagonal_fixes e f he hf⟩

theorem reconstruct (U : RealMatrix) : Q * relative U = U := by
  change Q * (Q.transpose * U) = U
  rw [← Matrix.mul_assoc, Q_right_orthogonal, Matrix.one_mul]

theorem relative_orthogonal (U : RealMatrix) (hU : U.transpose * U = 1) :
    (relative U).transpose * relative U = 1 := by
  calc
    _ = U.transpose * (Q * Q.transpose) * U := by
      simp only [relative, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = 1 := by rw [Q_right_orthogonal]; simpa using hU

theorem relative_fixes (U : RealMatrix) (hfix : U * D * U.transpose = A) :
    relative U * D * (relative U).transpose = D := by
  calc
    _ = Q.transpose * (U * D * U.transpose) * Q := by
      simp only [relative, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = D := by rw [hfix, Q_diagonalizes]

theorem solution_of_signs (e f : ℝ) (he : Sign e) (hf : Sign f) :
    (Q * signedDiagonal e f).transpose * (Q * signedDiagonal e f) = 1 ∧
    (Q * signedDiagonal e f) * D * (Q * signedDiagonal e f).transpose = A := by
  constructor
  · calc
      _ = (signedDiagonal e f).transpose * (Q.transpose * Q) * signedDiagonal e f := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Q_orthogonal]; simpa using signedDiagonal_orthogonal e f he hf
  · calc
      _ = Q * (signedDiagonal e f * D * (signedDiagonal e f).transpose) * Q.transpose := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A := by rw [signedDiagonal_fixes e f he hf, Q_conjugates]

/-- 对所有实U的充要条件，不预先假设U已在四个候选中。 -/
theorem all_solutions_iff (U : RealMatrix) :
    (U.transpose * U = 1 ∧ U * D * U.transpose = A) ↔
    ∃ e f : ℝ, Sign e ∧ Sign f ∧ U = Q * signedDiagonal e f := by
  constructor
  · rintro ⟨hU, hfix⟩
    obtain ⟨e, f, he, hf, hV⟩ :=
      (diagonal_stabilizer_iff (relative U)).mp
        ⟨relative_orthogonal U hU, relative_fixes U hfix⟩
    refine ⟨e, f, he, hf, ?_⟩
    calc
      U = Q * relative U := (reconstruct U).symm
      _ = Q * signedDiagonal e f := by rw [hV]
  · rintro ⟨e, f, he, hf, rfl⟩
    exact solution_of_signs e f he hf

private theorem signPair_signs (k : Fin 4) :
    Sign (signPair k).1 ∧ Sign (signPair k).2 := by
  fin_cases k <;> norm_num [signPair, Sign]

theorem candidate_solves (k : Fin 4) :
    (candidate k).transpose * candidate k = 1 ∧
    candidate k * D * (candidate k).transpose = A :=
  solution_of_signs (signPair k).1 (signPair k).2
    (signPair_signs k).1 (signPair_signs k).2

theorem all_solutions_enumerated (U : RealMatrix) :
    (U.transpose * U = 1 ∧ U * D * U.transpose = A) ↔
    ∃ k : Fin 4, U = candidate k := by
  rw [all_solutions_iff]
  constructor
  · rintro ⟨e, f, he, hf, hU⟩
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact ⟨0, by simpa [candidate, signPair] using hU⟩
    · exact ⟨2, by simpa [candidate, signPair] using hU⟩
    · exact ⟨3, by simpa [candidate, signPair] using hU⟩
    · exact ⟨1, by simpa [candidate, signPair] using hU⟩
  · rintro ⟨k, hU⟩
    exact ⟨(signPair k).1, (signPair k).2,
      (signPair_signs k).1, (signPair_signs k).2, hU⟩

private theorem Q_left_cancel {M N : RealMatrix} (h : Q * M = Q * N) : M = N := by
  calc
    M = (Q.transpose * Q) * M := by rw [Q_orthogonal]; simp
    _ = Q.transpose * (Q * M) := Matrix.mul_assoc _ _ _
    _ = Q.transpose * (Q * N) := by rw [h]
    _ = N := by rw [← Matrix.mul_assoc, Q_orthogonal, Matrix.one_mul]

/-- 四个符号选择产生四个不同的实矩阵。 -/
theorem candidate_injective : Function.Injective candidate := by
  intro k l h
  have hd : signedDiagonal (signPair k).1 (signPair k).2 =
      signedDiagonal (signPair l).1 (signPair l).2 := Q_left_cancel h
  have h0 := congrArg (fun M : RealMatrix => M 0 0) hd
  have h1 := congrArg (fun M : RealMatrix => M 1 1) hd
  change (signPair k).1 = (signPair l).1 at h0
  change (signPair k).2 = (signPair l).2 at h1
  fin_cases k <;> fin_cases l <;> norm_num [signPair] at h0 h1 ⊢

theorem candidate_zero : candidate 0 = Q := by
  have hs : signedDiagonal 1 1 = (1 : RealMatrix) := by
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [signedDiagonal]
  change Q * signedDiagonal 1 1 = Q
  rw [hs, Matrix.mul_one]

theorem candidate_one : candidate 1 = -Q := by
  have hs : signedDiagonal (-1) (-1) = -(1 : RealMatrix) := by
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [signedDiagonal]
  change Q * signedDiagonal (-1) (-1) = -Q
  rw [hs]
  simp

theorem signedDiagonal_det (e f : ℝ) : (signedDiagonal e f).det = e * f := by
  simp [signedDiagonal, Matrix.det_fin_two]

theorem candidate_det (k : Fin 4) :
    (candidate k).det = (signPair k).1 * (signPair k).2 := by
  simp only [candidate, Matrix.det_mul, Q_det, signedDiagonal_det, one_mul]

private theorem signPair_two : signPair 2 = (1, -1) := rfl
private theorem signPair_three : signPair 3 = (-1, 1) := rfl

theorem candidate_determinants :
    (candidate 0).det = 1 ∧ (candidate 1).det = 1 ∧
    (candidate 2).det = -1 ∧ (candidate 3).det = -1 := by
  simp only [candidate_det, signPair_two, signPair_three]
  norm_num [signPair]

private theorem candidate_eq_Q_iff (k : Fin 4) : candidate k = Q ↔ k = 0 := by
  constructor
  · intro h
    exact candidate_injective (h.trans candidate_zero.symm)
  · rintro rfl
    exact candidate_zero

private theorem candidate_eq_neg_Q_iff (k : Fin 4) : candidate k = -Q ↔ k = 1 := by
  constructor
  · intro h
    exact candidate_injective (h.trans candidate_one.symm)
  · rintro rfl
    exact candidate_one

private theorem candidate_eq_iff (k l : Fin 4) : candidate k = candidate l ↔ k = l := by
  constructor
  · intro h
    exact candidate_injective h
  · rintro rfl
    rfl

/-- 以二维正交矩阵的行列式为判据，旋转解恰为Q与-Q。 -/
theorem rotations_iff (U : RealMatrix)
    (hU : U.transpose * U = 1 ∧ U * D * U.transpose = A) :
    U.det = 1 ↔ U = Q ∨ U = -Q := by
  obtain ⟨k, rfl⟩ := (all_solutions_enumerated U).mp hU
  rw [candidate_det, candidate_eq_Q_iff, candidate_eq_neg_Q_iff]
  fin_cases k <;> norm_num [signPair]

/-- 另两个解行列式恰为-1，是二维正交分类中的反射。 -/
theorem reflections_iff (U : RealMatrix)
    (hU : U.transpose * U = 1 ∧ U * D * U.transpose = A) :
    U.det = -1 ↔ U = candidate 2 ∨ U = candidate 3 := by
  obtain ⟨k, rfl⟩ := (all_solutions_enumerated U).mp hU
  rw [candidate_det, candidate_eq_iff, candidate_eq_iff]
  fin_cases k <;> norm_num [signPair] <;> decide

theorem rotation_candidates_distinct : Q ≠ -Q := by
  intro h
  have hc : candidate 0 = candidate 1 := candidate_zero.trans (h.trans candidate_one.symm)
  have h01 : (0 : Fin 4) = 1 := candidate_injective hc
  norm_num at h01

theorem reflection_candidates_distinct : candidate 2 ≠ candidate 3 := by
  intro h
  have h23 : (2 : Fin 4) = 3 := candidate_injective h
  exact (by decide : (2 : Fin 4) ≠ 3) h23

end
end SpectralExample.Example33

#print axioms SpectralExample.Example33.Q_formula
#print axioms SpectralExample.Example33.Q_orthogonal
#print axioms SpectralExample.Example33.Q_right_orthogonal
#print axioms SpectralExample.Example33.Q_det
#print axioms SpectralExample.Example33.Q_conjugates
#print axioms SpectralExample.Example33.Q_diagonalizes
#print axioms SpectralExample.Example33.diagonal_stabilizer_iff
#print axioms SpectralExample.Example33.relative_orthogonal
#print axioms SpectralExample.Example33.relative_fixes
#print axioms SpectralExample.Example33.all_solutions_iff
#print axioms SpectralExample.Example33.candidate_solves
#print axioms SpectralExample.Example33.all_solutions_enumerated
#print axioms SpectralExample.Example33.candidate_injective
#print axioms SpectralExample.Example33.candidate_zero
#print axioms SpectralExample.Example33.candidate_one
#print axioms SpectralExample.Example33.candidate_det
#print axioms SpectralExample.Example33.candidate_determinants
#print axioms SpectralExample.Example33.rotations_iff
#print axioms SpectralExample.Example33.reflections_iff
#print axioms SpectralExample.Example33.rotation_candidates_distinct
#print axioms SpectralExample.Example33.reflection_candidates_distinct
