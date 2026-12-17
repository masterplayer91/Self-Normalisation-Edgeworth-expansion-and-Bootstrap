import HD44.GaussShift
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y D : Rows n p}
variable {a h q t : ℝ} {s : Vec p}
/-- Convexity of the exponential on the segment from zero to x,
and its supporting line at zero, give a one-sided endpoint bound. -/
theorem shell_exp (an : 0 ≤ a) (al : a ≤ 1) (x : ℝ) :
    exp (a*x) - exp (-a*x) ≤ 2*a*exp x := by
  have c := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) an
    (sub_nonneg.mpr al) (by ring : a+(1-a)=1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at c
  linarith only [c,add_one_le_exp (-a*x),mul_le_mul_of_nonneg_left (add_one_le_exp x) an,an]

theorem shell_likelihood (an : 0 ≤ a) (al : a ≤ 1) (w z : Vec n) :
    likelihood (a • w) z - likelihood ((-a) • w) z ≤
      2*a*exp (dot w w/2) * likelihood w z := by
  have neg : exp (-(a*a*dot w w/2)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (by have := dot_nn w; positivity))
  have b := mul_le_mul_of_nonneg_right (shell_exp an al (dot w z))
    (exp_pos (-(a*a*dot w w/2))).le
  have c := b.trans (mul_le_of_le_one_right (by positivity) neg)
  rw [sub_mul,←exp_add,←exp_add] at c
  unfold likelihood
  rw [dot_scale,dot_scale,dot_left,dot_left,neg_mul_neg]
  simp only [sub_eq_add_neg] at c ⊢
  rw [mul_assoc (2*a),←exp_add,add_comm (_/2),add_assoc,neg_add_cancel,add_zero]
  exact c

theorem shell_translate (an : 0 ≤ a) (al : a ≤ 1) (w : Vec n)
    {E : Set (Vec n)} (me : MeasurableSet E) :
    (freq n).real {z | a • w+z ∈ E} - (freq n).real {z | (-a) • w+z ∈ E} ≤
      2*a*exp (dot w w/2) * (freq n).real {z | w+z ∈ E} := by
  rw [translated_mass _ E me,translated_mass _ E me,translated_mass _ E me]
  have l : IntegrableOn (likelihood (a • w)) E (freq n) := (like_int _).integrableOn
  have r : IntegrableOn (likelihood ((-a) • w)) E (freq n) := (like_int _).integrableOn
  rw [← integral_sub l r, ← integral_const_mul]
  exact integral_mono (l.sub r) ((like_int w).integrableOn.const_mul _) (shell_likelihood an al w)

end HD44.Six.Counts.SparseRank.Tiles
