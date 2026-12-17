import PrepivotPolynomial

/-! Exponential bounds for two successive Efron draws. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

local instance drawInst (n : ℕ) : IsProbabilityMeasure (resamplingLaw n) := draws_prob n

abbrev Two (Ω : Type) (n : ℕ) := (Ω × Pick n) × Pick n
abbrev two {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) :=
  (μ.prod (resamplingLaw n)).prod (resamplingLaw n)

def deviation (b : ℝ) (u : Fin n → ℝ) (f g : Pick n) : Prop :=
  b < ∑ i, u i ∨ b < ∑ i, u (f i) ∨ b < ∑ i, u (f (g i))

def bump (u : Fin n → ℝ) (i : Fin n) := exp (u i) - 1
def cost (x : ℝ) := 1 + x + 9*x^2
lemma cost_nn (x : ℝ) : 0 ≤ cost x := by unfold cost; nlinarith [sq_nonneg (x+1),sq_nonneg x]

lemma bump_chain {x : ℝ} (hx : |x| ≤ 1/16) :
    exp (exp (exp x - 1) - 1) ≤ cost x := by
  have step {a : ℝ} (h : |a| ≤ 1/2) :
      exp a - 1 ≤ a + a^2 ∧ |exp a - 1| ≤ 2*|a| := by
    have hu := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |a| ≤ 1 by linarith))).2
    have hd := add_one_le_exp a
    constructor
    · linarith
    rw [abs_le]
    have hv : a^2 ≤ |a| := by nlinarith [sq_abs a,abs_nonneg a]
    constructor <;> linarith [le_abs_self a,neg_le_abs a]
  obtain ⟨a,b⟩ := step (show |x| ≤ 1/2 by linarith)
  have q : (exp x - 1)^2 ≤ 4*x^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [mul_pow,sq_abs,sq_abs] at this
    linarith
  obtain ⟨c,d⟩ := step (show |exp x - 1| ≤ 1/2 by linarith)
  have h1 : |exp x - 1| ≤ 3/2*|x| := by
    have v : x^2 ≤ |x|/16 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [abs_le]; constructor <;> linarith [add_one_le_exp x,le_abs_self x,neg_le_abs x,abs_nonneg x]
  have h2 : |exp (exp x - 1) - 1| ≤ 2*|x| := by
    have v : x^2 ≤ |x|/16 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [abs_le]; constructor <;> linarith [add_one_le_exp (exp x - 1),
      le_abs_self (exp x - 1),neg_le_abs (exp x - 1),abs_nonneg x]
  have q2 : (exp (exp x - 1) - 1)^2 ≤ 4*x^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [mul_pow,sq_abs,sq_abs] at this
    linarith
  have h := (step (show |exp (exp x - 1) - 1| ≤ 1/2 by linarith)).1
  unfold cost
  linarith

lemma sample_exp (hn : 0 < n) (u : Fin n → ℝ) :
    avg (fun f : Pick n => exp (∑ i, u (f i))) ≤ exp (∑ i, bump u i) := by
  have eq0 (f : Pick n) : exp (∑ i, u (f i)) = ∏ i, exp (u (f i)) := exp_sum _ _
  simp_rw [eq0]
  rw [avg_independence (fun _ i => exp (u i)), Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  have np : (0:ℝ) < n := by positivity
  let w := oneAvg (fun i => exp (u i))
  have eq : ∑ i, bump u i = (n:ℝ) * (w-1) := by
    simp [bump,w,oneAvg,Finset.sum_sub_distrib,mul_sub,mul_div_cancel₀,np.ne']
  rw [eq,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by unfold oneAvg; positivity)
    (by simpa [w] using add_one_le_exp (w-1)) _

lemma grow (u : Fin n → ℝ) : exp (∑ i, u i) ≤ exp (∑ i, bump u i) := by
  apply exp_le_exp.mpr
  exact Finset.sum_le_sum fun i _ => by unfold bump; linarith [add_one_le_exp (u i)]

lemma finite_deviation (hn : 0 < n) (b : ℝ) (u : Fin n → ℝ) (h : ∀ i, |u i| ≤ 1/16) :
    avg (fun f : Pick n => avg (fun g : Pick n => if deviation b u f g then (1:ℝ) else 0)) ≤
      3 * exp (-b) * ∏ i, cost (u i) := by
  let w (f g : Pick n) := if deviation b u f g then (1:ℝ) else 0
  have hd (f g : Pick n) : exp b*w f g ≤
      exp (∑ i, u i) + exp (∑ i, u (f i)) + exp (∑ i, u (f (g i))) := by
    have a := exp_pos (∑ i, u i)
    have c := exp_pos (∑ i, u (f i))
    have d := exp_pos (∑ i, u (f (g i)))
    unfold w
    split_ifs with h'
    · rcases h' with l | l | l <;> linarith [exp_lt_exp.mpr l]
    · linarith
  have av (f : Pick n) : exp b * avg (w f) ≤
      exp (∑ i, u i) + exp (∑ i, u (f i)) + exp (∑ i, bump u (f i)) := by
    rw [←avg_smul]
    apply (avg_mono (hd f)).trans
    rw [avg_add,avg_const hn]
    exact add_le_add le_rfl (sample_exp hn (u ∘ f))
  have h1 := avg_mono av
  rw [avg_smul,avg_add,avg_add,avg_const hn] at h1
  have h2 := sample_exp hn u
  have h3 := sample_exp hn (bump u)
  have h4 := grow u
  have h5 := grow (bump u)
  have h6 : exp (∑ i, bump (bump u) i) ≤ ∏ i, cost (u i) := by
    rw [exp_sum]
    exact Finset.prod_le_prod (fun i _ => (exp_pos _).le) (fun i _ => bump_chain (h i))
  apply le_of_mul_le_mul_left _ (exp_pos b)
  rw [show exp b * (3 * exp (-b) * ∏ i, cost (u i)) = 3 * ∏ i, cost (u i) by
    rw [exp_neg]; field_simp]
  change exp b * avg (fun f => avg (w f)) ≤ _
  linarith only [h1,h2,h3,h4,h5,h6]

end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.finite_deviation
