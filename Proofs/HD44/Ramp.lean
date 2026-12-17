import HD44.Refresh
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable {E : Type*} [MeasurableSpace E] {f g : E → ℝ}

/-- Pointwise boundedness, to justify every product and every use of Fubini. -/
structure BD (f : E → ℝ) : Prop where
  m : Measurable f
  cap : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C

theorem BD.int (b : BD f) (μ : Measure E) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨_,_,h⟩ := b.cap;exact int_bdd μ b.m h
theorem BD.const (c : ℝ) : BD (fun _ : E => c) :=
  ⟨measurable_const,|c|,abs_nonneg _,fun _ => le_rfl⟩
theorem BD.mul (h : BD f) (q : BD g) : BD (fun x => f x * g x) := by
  obtain ⟨c,cn,ch⟩ := h.cap; obtain ⟨d,dn,dh⟩ := q.cap
  exact ⟨h.m.mul q.m,c*d,mul_nonneg cn dn,fun x => by
    rw [abs_mul]; exact mul_le_mul (ch x) (dh x) (abs_nonneg _) cn⟩
theorem BD.add (h : BD f) (q : BD g) : BD (fun x => f x + g x) := by
  obtain ⟨c,cn,ch⟩ := h.cap; obtain ⟨d,dn,dh⟩ := q.cap
  exact ⟨h.m.add q.m,c+d,add_nonneg cn dn,fun x =>
    (abs_add_le _ _).trans (add_le_add (ch x) (dh x))⟩
theorem BD.sub (h : BD f) (q : BD g) : BD (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((BD.const (-1)).mul q)
theorem BD.sq (h : BD f) : BD (fun x => f x ^2) := by simpa only [pow_two] using h.mul h
theorem BD.ex (h : BD f) : BD (fun x => exp (f x)) := by
  obtain ⟨c,cn,ch⟩ := h.cap
  exact ⟨h.m.exp,exp c,exp_nonneg _,fun x => by
    rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (ch x))⟩
theorem BD.sum {I : Type*} {F : I → E → ℝ} (A : Finset I) (h : ∀ i, BD (F i)) :
    BD (fun x => ∑ i ∈ A,F i x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (BD.const (E:=E) 0)
  | @insert i A ne ih => simpa only [sum_insert ne] using (h i).add ih
theorem BD.comp {Ω : Type*} [MeasurableSpace Ω] {z : Ω → E}
    (h : BD f) (m : Measurable z) : BD (fun x => f (z x)) := by
  obtain ⟨c,cn,ch⟩ := h.cap
  exact ⟨h.m.comp m,c,cn,fun x => ch (z x)⟩

def ramp (B T z : ℝ) := -exp (-max 0 (z-(T-2*B)))
theorem ramp_mono (B T : ℝ) : Monotone (ramp B T) := by
  intro x y h
  exact neg_le_neg (exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl (sub_le_sub h le_rfl))))
theorem ramp_unit (B T x : ℝ) : |ramp B T x| ≤ 1 := by
  unfold ramp; rw [abs_neg,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left ..))
theorem BD.ramp_of (h : BD f) (B T : ℝ) : BD (fun x => ramp B T (f x)) :=
  ⟨by have := h.m;unfold ramp;fun_prop, 1,zero_le_one,fun _ => ramp_unit ..⟩

theorem ramp_step (vb : |v| ≤ B) (wb : |w| ≤ B) (h : T-B ≤ u) :
    (w-v) * exp (T-2*B-w) ≤ exp u * (ramp B T (u+w)-ramp B T (u+v)) := by
  have p : 0 ≤ u+w-(T-2*B) := by linarith [(abs_le.mp wb).1]
  have q : 0 ≤ u+v-(T-2*B) := by linarith [(abs_le.mp vb).1]
  unfold ramp;rw [max_eq_right p,max_eq_right q]
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (w-v)) (exp_nonneg (T-2*B-w))
  rw [←exp_add,show w-v+(T-2*B-w)=T-2*B-v by ring] at e
  rw [mul_sub,mul_neg,←exp_add,mul_neg,←exp_add,
      show u + -(u+w-(T-2*B))=T-2*B-w by ring,
      show u + -(u+v-(T-2*B))=T-2*B-v by ring]
  linarith

theorem ramp_gain (vb : |v| ≤ B) (wb : |w| ≤ B) (u T : ℝ) :
    exp (T-4*B)*(w-v)^2*(if T-B ≤ u then 1 else 0) ≤
      exp (u+w)*(w-v)*(ramp B T (u+w)-ramp B T (u+v)) := by
  rw [exp_add]
  by_cases h : T-B ≤ u
  · rw [if_pos h,mul_one]
    have s : (w-v)^2 * exp (T-3*B) ≤
        (w-v) * (exp u * (ramp B T (u+w)-ramp B T (u+v))) := by
      rcases le_total v w with l|l
      · have z := mul_le_mul_of_nonneg_left (ramp_step vb wb h) (sub_nonneg.mpr l)
        have e := exp_le_exp.mpr (show T-3*B ≤ T-2*B-w by linarith [(abs_le.mp wb).2])
        linarith only [z,mul_le_mul_of_nonneg_left e (sq_nonneg (w-v))]
      have z := mul_le_mul_of_nonneg_left (ramp_step wb vb h) (sub_nonneg.mpr l)
      have e := exp_le_exp.mpr (show T-3*B ≤ T-2*B-v by linarith [(abs_le.mp vb).2])
      linarith only [z,mul_le_mul_of_nonneg_left e (sq_nonneg (w-v))]
    have z := mul_le_mul_of_nonneg_left s (exp_nonneg w)
    have e := exp_le_exp.mpr (show T-4*B ≤ w+(T-3*B) by linarith [(abs_le.mp wb).1])
    rw [exp_add] at e
    linarith only [z,mul_le_mul_of_nonneg_left e (sq_nonneg (w-v))]
  rw [if_neg h,mul_zero,mul_assoc]
  apply mul_nonneg (by positivity)
  rcases le_total v w with l|l
  · exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (ramp_mono _ _ (by linarith)))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr (ramp_mono _ _ (by linarith)))
end Mill

end HD44.Six
