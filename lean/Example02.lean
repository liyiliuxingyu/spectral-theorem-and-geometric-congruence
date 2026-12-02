import EllipseClassification

/-! 导读 0.2：把椭圆拉伸到圆是一一对应，却不是全等。 -/
open SpectralExample.Example25 SpectralExample.EllipseClassification
namespace SpectralExample.Example02
noncomputable section
def E : Sym2 := ⟨6,0,1⟩
def C : Sym2 := ⟨1,0,1⟩
def stretch (p : Point) : Point := (Real.sqrt 6*p.1,p.2)
def undo (p : Point) : Point := (p.1/Real.sqrt 6,p.2)
def tip : Point := (1/Real.sqrt 6,0)
def opposite : Point := (-1/Real.sqrt 6,0)

theorem inverse_pair : Function.LeftInverse undo stretch ∧ Function.RightInverse undo stretch := by
  constructor <;> intro p <;> apply Prod.ext <;>
    simp [undo,stretch,← mul_div_assoc, mul_comm (Real.sqrt 6),Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<6)]
theorem stretch_value (p : Point) : qForm C (stretch p) = qForm E p := by
  simp [qForm,E,C,stretch]
  nlinarith [show (Real.sqrt 6)^2 = (6:ℝ) from Real.sq_sqrt (by norm_num),
    congrArg (fun z : ℝ => z*p.1^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6))]
theorem level_bijection (c : ℝ) :
    Nonempty ({p : Point // qForm E p = c} ≃ {p : Point // qForm C p = c}) := by
  refine ⟨{ toFun := fun p => ⟨stretch p, (stretch_value p).trans p.property⟩
            invFun := fun p => ⟨undo p, ?_⟩
            left_inv := fun p => Subtype.ext (inverse_pair.1 p)
            right_inv := fun p => Subtype.ext (inverse_pair.2 p) }⟩
  rw [← stretch_value, inverse_pair.2]
  exact p.property

private theorem ends : stretch tip = (1,0) ∧ stretch opposite = (-1,0) := by
  constructor <;> ext <;> simp [stretch,tip,opposite,← mul_div_assoc, mul_comm (Real.sqrt 6),
    Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<6)]
theorem tips_on_curve : qForm E tip = 1 ∧ qForm E opposite = 1 := by
  rw [← stretch_value,← stretch_value,ends.1,ends.2];norm_num [C,qForm]
theorem chord_changes : distanceSquared tip opposite = 2/3 ∧
    distanceSquared (stretch tip) (stretch opposite) = 4 := by
  constructor
  · change (1/Real.sqrt 6- -1/Real.sqrt 6)^2 + ((0:ℝ)-0)^2=2/3
    rw [← sub_div,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)];norm_num
  · rw [ends.1,ends.2];norm_num [distanceSquared]

private theorem positive (a : ℝ) (ha : 0 < a) : PositiveDefinite ⟨a,0,1⟩ := by
  intro p hp
  simp only [qForm, mul_zero, zero_mul, add_zero, one_mul]
  by_cases h : p.1 = 0
  · have h' : p.2 ≠ 0 := fun k => hp (Prod.ext h k)
    nlinarith [sq_pos_of_ne_zero h', mul_nonneg ha.le (sq_nonneg p.1)]
  · nlinarith [mul_pos ha (sq_pos_of_ne_zero h),sq_nonneg p.2]
theorem no_rigid_congruence : ¬ RigidCongruent E C := by
  intro h
  have he := (rigidCongruent_iff_sameSpectrum E C (positive 6 (by norm_num)) (positive 1 (by norm_num))).mp h
  rw [symMatrix_charpoly,symMatrix_charpoly] at he
  have hn := congrArg (Polynomial.eval (0:ℝ)) he
  norm_num [E,C,trace,determinant] at hn

end
end SpectralExample.Example02
#print axioms SpectralExample.Example02.inverse_pair
#print axioms SpectralExample.Example02.stretch_value
#print axioms SpectralExample.Example02.level_bijection
#print axioms SpectralExample.Example02.tips_on_curve
#print axioms SpectralExample.Example02.chord_changes
#print axioms SpectralExample.Example02.no_rigid_congruence
