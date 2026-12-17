import HD44.Refresh
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

open Wild45 (setAt)
variable {E J : Type*} [MeasurableSpace E] (Q : Fin n → ProbabilityMeasure E)
  {f : Fin n → E → ℂ} {g : (Fin n → E) → ℂ} {loss : Fin n → ℝ}
  {T : Finset (Fin n)} {F : J → (Fin n → E) → ℂ} {U : J → ℝ}

theorem increment (z : ℂ) (h : ‖z‖ ≤ u) :
    ‖Complex.exp z - 1‖ ≤ 2*u * exp u := by
  have un := le_trans (norm_nonneg _) h
  rcases le_total u 1 with h'|h'
  · refine (Complex.norm_exp_sub_one_le (h.trans h')).trans ?_
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp un))
  · apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp,norm_one]
    have a := exp_le_exp.mpr ((Complex.re_le_norm z).trans h)
    nlinarith [one_le_exp un]

def intCost : ℝ := 1 + 2*exp 3

theorem pay_interaction (bp : 0 ≤ C) (up : 0 ≤ u) (h : b ≤ a+3) :
    C*exp a + (C*(2*u*exp u))*exp b ≤ C*exp (a + intCost*u) := by
  have z := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity : 0 ≤ C*(2*u*exp u))
  apply (add_le_add le_rfl z).trans
  rw [exp_add,show intCost*u = u+2*exp 3*u by unfold intCost;ring,exp_add,exp_add]
  have p : 1+2*exp 3*u*exp u ≤ exp u * exp (2*exp 3*u) := by
    nlinarith only [one_le_exp up,mul_le_mul_of_nonneg_left (add_one_le_exp (2*exp 3*u))
      (exp_nonneg u)]
  convert mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ C*exp a) using 1 <;> ring

def integrand (f : Fin n → E → ℂ) (F : J → (Fin n → E) → ℂ) (A : Finset J)
    (g : (Fin n → E) → ℂ) (x : Fin n → E) :=
  (∏ i, f i (x i)) * g x * Complex.exp (∑ j ∈ A,F j x)

theorem int_integrand (fm : ∀ i, Measurable (f i)) (fu : ∀ i y, ‖f i y‖ ≤ 1)
    (Fm : ∀ j, Measurable (F j)) (Fb : ∀ j x, ‖F j x‖ ≤ U j)
    (bp : 0 ≤ C) (gm : Measurable g) (gb : ∀ x, ‖g x‖ ≤ C) (A : Finset J) :
    Integrable (integrand f F A g) (indRows Q) := by
  refine complex_bdd (C:=C * exp (∑ j ∈ A,U j)) ?_ ?_
  · unfold integrand
    have p : Measurable (fun x : Fin n → E => ∏ i,f i (x i)) :=
      Finset.measurable_prod _ fun i _ => (fm i).comp (measurable_pi_apply _)
    have z : Measurable (fun x => ∑ j ∈ A,F j x) :=
      Finset.measurable_sum _ fun j _ => Fm j
    exact (p.mul gm).mul (Complex.continuous_exp.measurable.comp z)
  intro x
  unfold integrand
  rw [norm_mul,norm_mul,Complex.norm_exp]
  have h := (mul_le_mul (prod_unit univ fu x) (gb x) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  refine mul_le_mul h (exp_le_exp.mpr ?_) (exp_nonneg _) bp
  exact (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum (fun j _ => Fb j x)))

theorem interactions (fm : ∀ i, Measurable (f i)) (fu : ∀ i y, ‖f i y‖ ≤ 1)
    (du : ∀ i, loss i ≤ 1)
    (dec : ∀ i, ‖∫ y,f i y ∂(Q i:Measure E)‖ ≤ exp (-(loss i)))
    (Fm : ∀ j, Measurable (F j)) (Fb : ∀ j x, ‖F j x‖ ≤ U j)
    (Un : ∀ j, 0 ≤ U j) (Ss : J → Finset (Fin n)) (Fs : ∀ j, Uses (Ss j) (F j))
    (Sd : ∀ j,(Ss j).card ≤ 3)
    (bp : 0 ≤ C) (gm : Measurable g) (gb : ∀ x, ‖g x‖ ≤ C) (gs : Uses T g)
    (A : Finset J) :
    ‖∫ x, integrand f F A g x ∂indRows Q‖ ≤
        C * exp (T.card - (∑ i, loss i) + intCost * ∑ j ∈ A,U j) := by
  classical
  induction A using Finset.induction_on generalizing T g C with
  | empty =>
    have q := decouple Q fm fu du dec bp gm gb gs univ
    simpa [integrand,← Finset.sum_filter] using q
  | @insert j A ja ih =>
    let h := fun x => g x * (Complex.exp (F j x) - 1)
    let B := C*(2*U j*exp (U j))
    have hp : 0 ≤ B := by have := Un j;unfold B; positivity
    have hm : Measurable h := gm.mul (((Complex.continuous_exp.measurable.comp (Fm j))).sub measurable_const)
    have hb (x) : ‖h x‖ ≤ B := by
      unfold h;rw [norm_mul]
      exact mul_le_mul (gb x) (increment _ (Fb j x)) (norm_nonneg _) bp
    have hs : Uses (T ∪ Ss j) h := by
      intro i hi x y
      simp only [mem_union,not_or] at hi
      simp only [h,gs i hi.1 x y,Fs j i hi.2 x y]
    have split (x) : integrand f F (insert j A) g x =
        integrand f F A g x + integrand f F A h x := by
      unfold integrand h; rw [sum_insert ja,Complex.exp_add]; ring
    simp_rw [split]
    rw [integral_add (int_integrand Q fm fu Fm Fb bp gm gb A)
      (int_integrand Q fm fu Fm Fb hp hm hb A),sum_insert ja]
    refine ((norm_add_le _ _).trans (add_le_add (ih bp gm gb gs) (ih hp hm hb hs))).trans ?_
    rw [mul_add intCost,←add_assoc,add_right_comm _ (intCost*U j)]
    apply pay_interaction bp (Un j)
    have t : ((T ∪ Ss j).card:ℝ) ≤ T.card + (3:ℝ) := by
      exact_mod_cast (card_union_le T (Ss j)).trans (Nat.add_le_add_left (Sd j) _)
    linarith

end HD44.Six
