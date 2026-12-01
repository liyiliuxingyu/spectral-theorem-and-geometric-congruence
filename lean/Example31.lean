import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Example 3.1: two reflections and the doubled angle

Angles in Lean are radians. Matrices act actively on column vectors, so the
rightmost factor acts first. The reflection line has direction beta; beta is
not itself the rotation angle of the composite. Distances on real pairs below
are explicitly Euclidean distances, rather than the default product metric.
-/

namespace SpectralExample.Example31
noncomputable section
open Matrix
open scoped Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Point := ℝ × ℝ

def rotation (theta : ℝ) : Mat :=
  !![Real.cos theta, -Real.sin theta; Real.sin theta, Real.cos theta]

def S : Mat := !![1, 0; 0, -1]

def reflection (beta : ℝ) : Mat :=
  !![Real.cos (2 * beta), Real.sin (2 * beta);
     Real.sin (2 * beta), -Real.cos (2 * beta)]

def applyMatrix (M : Mat) (p : Point) : Point :=
  (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)

def distanceSquared (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def euclideanDistance (p q : Point) : ℝ := Real.sqrt (distanceSquared p q)

def Orthogonal (M : Mat) : Prop := M.transpose * M = 1 ∧ M * M.transpose = 1

/-- Rightmost-first composition is also verified at the level of point actions. -/
theorem applyMatrix_mul (M N : Mat) (p : Point) :
    applyMatrix (M * N) p = applyMatrix M (applyMatrix N p) := by
  apply Prod.ext <;>
    simp [applyMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Conjugating horizontal reflection by rotation gives reflection in the beta line. -/
theorem reflection_conjugate (beta : ℝ) :
    rotation beta * S * rotation (-beta) = reflection beta := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, reflection, S, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_two_mul', Real.sin_two_mul] <;> ring

/-- The unit vector along the stated reflection line is fixed. -/
theorem reflection_axis_fixed (beta : ℝ) :
    applyMatrix (reflection beta) (Real.cos beta, Real.sin beta) =
      (Real.cos beta, Real.sin beta) := by
  apply Prod.ext
  · change Real.cos (2 * beta) * Real.cos beta +
      Real.sin (2 * beta) * Real.sin beta = Real.cos beta
    rw [Real.cos_two_mul', Real.sin_two_mul]
    calc
      _ = Real.cos beta * (Real.sin beta ^ 2 + Real.cos beta ^ 2) := by ring
      _ = Real.cos beta := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · change Real.sin (2 * beta) * Real.cos beta +
      -Real.cos (2 * beta) * Real.sin beta = Real.sin beta
    rw [Real.cos_two_mul', Real.sin_two_mul]
    calc
      _ = Real.sin beta * (Real.sin beta ^ 2 + Real.cos beta ^ 2) := by ring
      _ = Real.sin beta := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- First S, then reflection beta: the rotation angle is +2 beta. -/
theorem reflection_after_horizontal (beta : ℝ) :
    reflection beta * S = rotation (2 * beta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, S, rotation, Matrix.mul_apply, Fin.sum_univ_two]

/-- First reflection beta, then S: the rotation angle is -2 beta. -/
theorem horizontal_after_reflection (beta : ℝ) :
    S * reflection beta = rotation (-(2 * beta)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, S, rotation, Matrix.mul_apply, Fin.sum_univ_two]

theorem rotation_neg (theta : ℝ) : rotation (-theta) = (rotation theta).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, Matrix.transpose_apply]

theorem rotation_orthogonal (theta : ℝ) : Orthogonal (rotation theta) := by
  have h := Real.sin_sq_add_cos_sq theta
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    nlinarith [h]

theorem reflection_transpose (beta : ℝ) :
    (reflection beta).transpose = reflection beta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflection, Matrix.transpose_apply]

theorem reflection_orthogonal (beta : ℝ) : Orthogonal (reflection beta) := by
  have h := Real.sin_sq_add_cos_sq (2 * beta)
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [reflection, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    nlinarith [h]

theorem reflection_involution (beta : ℝ) : reflection beta * reflection beta = 1 := by
  have h := (reflection_orthogonal beta).1
  rwa [reflection_transpose] at h

/-- Reversing the order undoes the composite, in both orders. -/
theorem reversed_order_is_inverse (beta : ℝ) :
    (reflection beta * S) * (S * reflection beta) = 1 ∧
      (S * reflection beta) * (reflection beta * S) = 1 := by
  rw [reflection_after_horizontal, horizontal_after_reflection, rotation_neg]
  exact ⟨(rotation_orthogonal (2 * beta)).2, (rotation_orthogonal (2 * beta)).1⟩

theorem rotation_distanceSquared (theta : ℝ) (p q : Point) :
    distanceSquared (applyMatrix (rotation theta) p) (applyMatrix (rotation theta) q) =
      distanceSquared p q := by
  calc
    _ = (Real.sin theta ^ 2 + Real.cos theta ^ 2) * distanceSquared p q := by
      simp [distanceSquared, applyMatrix, rotation,
        -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]
      ring
    _ = distanceSquared p q := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem reflection_distanceSquared (beta : ℝ) (p q : Point) :
    distanceSquared (applyMatrix (reflection beta) p) (applyMatrix (reflection beta) q) =
      distanceSquared p q := by
  calc
    _ = (Real.sin (2 * beta) ^ 2 + Real.cos (2 * beta) ^ 2) * distanceSquared p q := by
      simp [distanceSquared, applyMatrix, reflection,
        -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]
      ring
    _ = distanceSquared p q := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Every pair of points keeps its Euclidean distance in either composition order. -/
theorem both_composites_preserve_distance (beta : ℝ) (p q : Point) :
    euclideanDistance (applyMatrix (reflection beta * S) p)
      (applyMatrix (reflection beta * S) q) = euclideanDistance p q ∧
    euclideanDistance (applyMatrix (S * reflection beta) p)
      (applyMatrix (S * reflection beta) q) = euclideanDistance p q := by
  rw [reflection_after_horizontal, horizontal_after_reflection]
  constructor <;> unfold euclideanDistance <;> rw [rotation_distanceSquared]

/-- beta=pi/6 is a 30-degree reflection line, and 2 beta=pi/3 is 60 degrees. -/
theorem thirty_degree_matrices :
    reflection (Real.pi / 6) = !![(1 / 2 : ℝ), Real.sqrt 3 / 2;
      Real.sqrt 3 / 2, -(1 / 2)] ∧
    reflection (Real.pi / 6) * S = !![(1 / 2 : ℝ), -Real.sqrt 3 / 2;
      Real.sqrt 3 / 2, 1 / 2] ∧
    S * reflection (Real.pi / 6) = !![(1 / 2 : ℝ), Real.sqrt 3 / 2;
      -Real.sqrt 3 / 2, 1 / 2] := by
  have ha : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
  rw [reflection_after_horizontal, horizontal_after_reflection]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [reflection, ha]
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotation, ha, neg_div]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotation, ha, neg_div]

/-- The special angle is explicitly +pi/3 in one order and -pi/3 in the other. -/
theorem thirty_degree_angles :
    reflection (Real.pi / 6) * S = rotation (Real.pi / 3) ∧
    S * reflection (Real.pi / 6) = rotation (-(Real.pi / 3)) := by
  have ha : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
  rw [reflection_after_horizontal, horizontal_after_reflection, ha]
  exact ⟨rfl, rfl⟩

/-- These are the intermediate points in the two reflection chains. -/
theorem thirty_degree_intermediate_points :
    applyMatrix S (2, 0) = (2, 0) ∧
    applyMatrix (reflection (Real.pi / 6)) (2, 0) = (1, Real.sqrt 3) ∧
    applyMatrix S (1, Real.sqrt 3) = (1, -Real.sqrt 3) := by
  constructor
  · apply Prod.ext <;> simp [applyMatrix, S]
  · constructor
    · rw [thirty_degree_matrices.1]
      apply Prod.ext <;> simp [applyMatrix]
    · apply Prod.ext <;> simp [applyMatrix, S]

/-- Both actual images of the point (2,0), including the signs of sqrt 3. -/
theorem thirty_degree_point_images :
    applyMatrix (reflection (Real.pi / 6) * S) (2, 0) = (1, Real.sqrt 3) ∧
    applyMatrix (S * reflection (Real.pi / 6)) (2, 0) = (1, -Real.sqrt 3) := by
  rw [thirty_degree_matrices.2.1, thirty_degree_matrices.2.2]
  constructor <;> apply Prod.ext <;> simp [applyMatrix]

/-- The positive-order image returns to the original point under the inverse. -/
theorem thirty_degree_inverse_restores :
    applyMatrix (S * reflection (Real.pi / 6)) (1, Real.sqrt 3) = (2, 0) := by
  have hroot : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [thirty_degree_matrices.2.2]
  apply Prod.ext <;> simp [applyMatrix] <;> nlinarith [hroot]

/-- This swap of order really changes the matrix, not only its description. -/
theorem thirty_degree_order_matters :
    reflection (Real.pi / 6) * S ≠ S * reflection (Real.pi / 6) := by
  intro h
  have hp := congrArg (fun M : Mat => applyMatrix M (2, 0)) h
  dsimp only at hp
  rw [thirty_degree_point_images.1, thirty_degree_point_images.2] at hp
  have hs := congrArg Prod.snd hp
  have hpos : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  dsimp at hs
  linarith

private lemma sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  calc
    Real.sqrt (4 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by congr 1; norm_num
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- Each image lies on the circle of radius 2 centered at the origin. -/
theorem thirty_degree_image_radii :
    euclideanDistance (1, Real.sqrt 3) (0, 0) = 2 ∧
    euclideanDistance (1, -Real.sqrt 3) (0, 0) = 2 := by
  have hroot : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hplus : distanceSquared (1, Real.sqrt 3) (0, 0) = 4 := by
    norm_num [distanceSquared, hroot]
  have hminus : distanceSquared (1, -Real.sqrt 3) (0, 0) = 4 := by
    norm_num [distanceSquared, hroot]
  constructor <;> unfold euclideanDistance
  · rw [hplus]
    exact sqrt_four
  · rw [hminus]
    exact sqrt_four

/-- Actual chord lengths: two 60-degree chords have length 2, and the
120-degree chord between the two images has length 2 sqrt 3. -/
theorem thirty_degree_chord_lengths :
    euclideanDistance (2, 0) (1, Real.sqrt 3) = 2 ∧
    euclideanDistance (2, 0) (1, -Real.sqrt 3) = 2 ∧
    euclideanDistance (1, Real.sqrt 3) (1, -Real.sqrt 3) = 2 * Real.sqrt 3 := by
  have hroot : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hplus : distanceSquared (2, 0) (1, Real.sqrt 3) = 4 := by
    norm_num [distanceSquared, hroot]
  have hminus : distanceSquared (2, 0) (1, -Real.sqrt 3) = 4 := by
    norm_num [distanceSquared, hroot]
  have hbetween : distanceSquared (1, Real.sqrt 3) (1, -Real.sqrt 3) =
      (2 * Real.sqrt 3) ^ 2 := by
    dsimp only [distanceSquared, Prod.fst, Prod.snd]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold euclideanDistance
    rw [hplus]
    exact sqrt_four
  · unfold euclideanDistance
    rw [hminus]
    exact sqrt_four
  · unfold euclideanDistance
    rw [hbetween]
    exact Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

end
end SpectralExample.Example31

#print axioms SpectralExample.Example31.reflection_conjugate
#print axioms SpectralExample.Example31.reflection_axis_fixed
#print axioms SpectralExample.Example31.reflection_after_horizontal
#print axioms SpectralExample.Example31.horizontal_after_reflection
#print axioms SpectralExample.Example31.rotation_orthogonal
#print axioms SpectralExample.Example31.reflection_orthogonal
#print axioms SpectralExample.Example31.reflection_involution
#print axioms SpectralExample.Example31.reversed_order_is_inverse
#print axioms SpectralExample.Example31.rotation_distanceSquared
#print axioms SpectralExample.Example31.reflection_distanceSquared
#print axioms SpectralExample.Example31.both_composites_preserve_distance
#print axioms SpectralExample.Example31.thirty_degree_matrices
#print axioms SpectralExample.Example31.thirty_degree_point_images
#print axioms SpectralExample.Example31.thirty_degree_inverse_restores
#print axioms SpectralExample.Example31.thirty_degree_order_matters
#print axioms SpectralExample.Example31.thirty_degree_angles
#print axioms SpectralExample.Example31.thirty_degree_intermediate_points
#print axioms SpectralExample.Example31.thirty_degree_image_radii
#print axioms SpectralExample.Example31.thirty_degree_chord_lengths
