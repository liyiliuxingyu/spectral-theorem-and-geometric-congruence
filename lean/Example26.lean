import Example26Algebra
import SpectralCongruence

/-! 例 2.6：直接用欧氏弦长排除两条单位等值曲线之间的等距同构。 -/
open scoped Matrix
open SpectralExample.Example26Algebra SpectralBook
namespace SpectralExample.Example26
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Shape (A : RealMatrix) := SpectralBook.QuadraticLevel A 1

theorem value_C (p : Plane) : quadraticValue C p = (p 0)^2+(p 1)^2 := by
  simp [quadraticValue, C, dotProduct, Fin.sum_univ_two, pow_two]

theorem value_J (p : Plane) : quadraticValue J p = (p 0)^2+(p 0)*(p 1)+(p 1)^2 := by
  simp [quadraticValue, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two]
  ring

private theorem chord_sq (p q : Plane) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

theorem circle_bound (p q : Shape C) : dist p q ^ 2 ≤ 4 := by
  change dist p.val q.val ^ 2 ≤ 4
  rw [chord_sq]
  have hp := p.property
  have hq := q.property
  rw [value_C] at hp hq
  nlinarith only [hp, hq, sq_nonneg (p.val 0 + q.val 0), sq_nonneg (p.val 1 + q.val 1)]

private theorem radius_bound (p : Shape J) : (p.val 0)^2+(p.val 1)^2 ≤ 2 := by
  have h := p.property
  rw [value_J] at h
  nlinarith only [h, sq_nonneg (p.val 0+p.val 1)]

theorem jordan_bound (p q : Shape J) : dist p q ^ 2 ≤ 8 := by
  change dist p.val q.val ^ 2 ≤ 8
  rw [chord_sq]
  nlinarith only [radius_bound p, radius_bound q, sq_nonneg (p.val 0 + q.val 0),
    sq_nonneg (p.val 1 + q.val 1)]

private def point (a b : ℝ) : Plane := !₂[a,b]
private theorem point_zero (a b : ℝ) : point a b 0 = a := rfl
private theorem point_one (a b : ℝ) : point a b 1 = b := rfl

theorem circle_attains : ∃ p q : Shape C, dist p q ^ 2 = 4 := by
  let p : Plane := point 1 0
  let q : Plane := point (-1) 0
  have hp : quadraticValue C p = 1 := by norm_num [value_C, p, point_zero, point_one]
  have hq : quadraticValue C q = 1 := by norm_num [value_C, q, point_zero, point_one]
  refine ⟨⟨p,hp⟩,⟨q,hq⟩,?_⟩
  change dist p q ^ 2 = 4
  norm_num [chord_sq,p,q,point_zero,point_one]

theorem jordan_attains : ∃ p q : Shape J, dist p q ^ 2 = 8 := by
  let p : Plane := point 1 (-1)
  let q : Plane := point (-1) 1
  have hp : quadraticValue J p = 1 := by norm_num [value_J, p, point_zero, point_one]
  have hq : quadraticValue J q = 1 := by norm_num [value_J, q, point_zero, point_one]
  refine ⟨⟨p,hp⟩,⟨q,hq⟩,?_⟩
  change dist p q ^ 2 = 8
  norm_num [chord_sq,p,q,point_zero,point_one]

theorem no_isometry_into_circle : ¬ ∃ f : Shape J → Shape C, Isometry f := by
  rintro ⟨f,hf⟩
  obtain ⟨p,q,hpq⟩ := jordan_attains
  have h := circle_bound (f p) (f q)
  rw [hf.dist_eq p q, hpq] at h
  norm_num at h

theorem same_spectrum_not_isometric :
    C.charpoly = J.charpoly ∧ ¬ Nonempty (Shape C ≃ᵢ Shape J) := by
  refine ⟨same_characteristic_polynomial,?_⟩
  rintro ⟨e⟩
  exact no_isometry_into_circle ⟨e.symm, e.symm.isometry⟩
end
end SpectralExample.Example26
#print axioms SpectralExample.Example26.circle_bound
#print axioms SpectralExample.Example26.circle_attains
#print axioms SpectralExample.Example26.jordan_bound
#print axioms SpectralExample.Example26.jordan_attains
#print axioms SpectralExample.Example26.no_isometry_into_circle
#print axioms SpectralExample.Example26.same_spectrum_not_isometric
