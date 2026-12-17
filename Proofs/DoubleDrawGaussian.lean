import DoubleDrawMeasure

open private SelfNormalized.RareMoments.normal_moments SelfNormalized.RareMoments.normal_pow
  SelfNormalized.Occupancy.exp_linear_integral from Self_Normalized_Bootstrap
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

attribute [local instance] drawInst

structure CenterScore (h : ℝ → ℝ) : Prop where
  meas : Measurable h
  int : Integrable h N01
  sq : Integrable (fun x => (h x)^2) N01
  mean : (∫ x, h x ∂N01) = 0
  second : (∫ x, (h x)^2 ∂N01) ≤ 2
  growth : ∀ x, |h x| ≤ 1+x^2

theorem gauss_pow (k : ℕ) : Integrable (fun x:ℝ => x^k) N01 := by
  simpa using SelfNormalized.RareMoments.normal_pow 0 k

theorem gauss_mom : (∫ x:ℝ, x ∂N01) = 0 ∧ (∫ x:ℝ, x^2 ∂N01) = 1 ∧
    (∫ x:ℝ, x^4 ∂N01) = 3 := by
  simpa using SelfNormalized.RareMoments.normal_moments 0

theorem linear_score : CenterScore id := by
  refine ⟨measurable_id,by simpa using gauss_pow 1,gauss_pow 2,gauss_mom.1,
    gauss_mom.2.1.le.trans (by norm_num),?_⟩
  intro x
  simp only [id_eq]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]

theorem quadratic_score : CenterScore (fun x => x^2 - 1) := by
  have eq : (fun x : ℝ => (x^2 - 1)^2) = fun x => x^4 - 2*x^2 + 1 := by funext x; ring
  have it := (gauss_pow 2).const_mul (2:ℝ)
  have h : Integrable (fun x : ℝ => x^4 - 2*x^2) N01 := (gauss_pow 4).sub it
  refine ⟨by fun_prop,(gauss_pow 2).sub (integrable_const _),?_,?_,?_,?_⟩
  · rw [eq]; exact h.add (integrable_const _)
  · rw [integral_sub (gauss_pow 2) (integrable_const _),gauss_mom.2.1]; simp
  · rw [eq,integral_add h (integrable_const _),integral_sub (gauss_pow 4) it,
      integral_const_mul,gauss_mom.2.1,gauss_mom.2.2]
    norm_num
  · intro x; rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]

theorem CenterScore.neg {h} (c : CenterScore h) : CenterScore (fun x => -h x) := by
  refine ⟨c.meas.neg,c.int.neg,?_,?_,?_,?_⟩
  · simpa only [neg_sq] using c.sq
  · rw [integral_neg,c.mean,neg_zero]
  · simpa only [neg_sq] using c.second
  · simpa only [abs_neg] using c.growth

lemma price_integral {h} (c : CenterScore h) (a : ℝ) :
    Integrable (fun x => cost (a*h x)) N01 ∧
    (∫ x, cost (a*h x) ∂N01) ≤ exp (18*a^2) := by
  have e : (fun x => cost (a*h x)) =
      fun x => (1+a*h x) + (9*a^2)*(h x)^2 := by funext; unfold cost; ring
  rw [e]
  have ha := c.int.const_mul a
  have hb := c.sq.const_mul (9*a^2)
  have hd : Integrable (fun x => 1+a*h x) N01 := (integrable_const (μ:=N01) (1:ℝ)).add ha
  refine ⟨hd.add hb,?_⟩
  rw [integral_add hd hb,integral_add (integrable_const _) ha,
    integral_const_mul,integral_const_mul,c.mean]
  simp only [mul_zero,add_zero,integral_const,measureReal_univ_eq_one,one_smul]
  nlinarith [mul_le_mul_of_nonneg_left c.second (sq_nonneg a),add_one_le_exp (18*a^2)]

def scorePrice (n : ℕ) (h : ℝ → ℝ) (a : ℝ) (x : Fin n → ℝ) :=
  ∏ i, cost (a*h (x i))

lemma price_product {h} (c : CenterScore h) (a : ℝ) :
    Integrable (scorePrice n h a) (gaussianColumn n) ∧
    (∫ x, scorePrice n h a x ∂gaussianColumn n) ≤ exp (n*(18*a^2)) := by
  letI : MeasureSpace ℝ := ⟨N01⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) := inferInstanceAs (IsProbabilityMeasure N01)
  have k := price_integral c a
  constructor
  · exact Integrable.fintype_prod (f:=fun _ : Fin n => fun x => cost (a*h x)) (fun _ => k.1)
  have eq : (∫ x, scorePrice n h a x ∂gaussianColumn n) =
      ∏ _i : Fin n, (∫ x, cost (a*h x) ∂N01) :=
    integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => ℝ) (fun _ x => cost (a*h x))
  rw [eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin,exp_nat_mul]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => cost_nn _)) k.2 _

def light (t : ℝ) (n : ℕ) := {x : Fin n → ℝ | ∀ i, |x i| ≤ 10*t}
def scale (n : ℕ) (t : ℝ) := t / sqrt n
def cheap (t : ℝ) := exp (-10*t^2)
def badScore (n : ℕ) (h : ℝ → ℝ) (t : ℝ) :=
  {w : Two (Fin n → ℝ) n | w.1.1 ∈ light t n ∧ deviation (100*t^2)
    (fun i => scale n t * h (w.1.1 i)) w.1.2 w.2}

theorem score_tail (hn : 0<n) {h} (c : CenterScore h) {t : ℝ} (ht : 1 ≤ t)
    (hs : scale n t*(1+(10*t)^2) ≤ 1/16) :
    (two (gaussianColumn n) n).real (badScore n h t) ≤ 3 * cheap t := by
  have ht' : 0<t := by linarith
  have ma : MeasurableSet (light t n) := by
    unfold light
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).abs measurable_const
  let a := scale n t
  have hp := price_product (n:=n) c a
  have m : Measurable (fun x : Fin n → ℝ => fun i => a * h (x i)) :=
    measurable_pi_lambda _ fun i => measurable_const.mul (c.meas.comp (measurable_pi_apply i))
  have hsmall (x : Fin n → ℝ) (hx : x ∈ light t n) (i : Fin n) :
      |a * h (x i)| ≤ 1/16 := by
    have h0 : 0≤a := by unfold a scale; positivity
    rw [abs_mul,abs_of_nonneg h0]
    have q := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    rw [sq_abs] at q
    exact (mul_le_mul_of_nonneg_left ((c.growth _).trans (by linarith)) h0).trans hs
  refine (deviation_measure hn _ _ ma _ m _ hsmall (scorePrice n h a) hp.1
    (fun x => Finset.prod_nonneg fun i _ => cost_nn _) (fun _ _ => le_rfl)).trans ?_
  refine (mul_le_mul_of_nonneg_left hp.2 (by positivity : (0:ℝ) ≤ 3 * exp (-(100*t^2)))).trans ?_
  rw [mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have e : (n:ℝ)*a^2 = t^2 := by
    unfold a scale
    rw [div_pow,sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  nlinarith [sq_nonneg t]

lemma normal_upper (t : ℝ) (ht : 0<t) :
    N01.real {x | 10*t < x} ≤ cheap t := by
  let v := 10*t
  have hv : 0<v := by unfold v; positivity
  have hi : Integrable (fun x => exp (v*x)) N01 := by
    by_contra hh
    have e := SelfNormalized.Occupancy.exp_linear_integral v
    rw [integral_undef hh] at e
    exact (exp_ne_zero _) e.symm
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all N01 (fun x => (exp_pos (v*x)).le)) hi (exp (v^2))
  rw [SelfNormalized.Occupancy.exp_linear_integral] at h
  have sub : {x | 10*t < x} ⊆ {x | exp (v^2) ≤ exp (v*x)} := by
    intro x hx
    exact exp_le_exp.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left (le_of_lt hx) hv.le)
  apply (measureReal_mono sub).trans
  apply le_of_mul_le_mul_left _ (exp_pos (v^2))
  refine h.trans ?_
  unfold cheap
  rw [← exp_add]
  apply exp_le_exp.mpr
  unfold v
  nlinarith [sq_nonneg t]


lemma light_tail (t : ℝ) (ht : 0<t) :
    (gaussianColumn n).real (light t n)ᶜ ≤ n*(2*cheap t) := by
  have flip : MeasurePreserving (fun x : ℝ => -x) N01 N01 := by
    refine ⟨measurable_neg,?_⟩
    simpa using (ProbabilityTheory.gaussianReal_map_const_mul (μ := (0:ℝ)) (v := (1:ℝ≥0)) (-1))
  let E := {x : ℝ | 10*t < x}
  let R := E ∪ ((fun x : ℝ => -x) ⁻¹' E)
  have a : N01.real R ≤ 2*cheap t := by
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (normal_upper t ht)
      ((pull_real flip E).trans (normal_upper t ht)))
  have sub : (light t n)ᶜ ⊆ ⋃ i : Fin n, {x : Fin n → ℝ | x i ∈ R} := by
    intro x hx
    change ¬ ∀ i, |x i| ≤ 10*t at hx
    push_neg at hx
    obtain ⟨i,hi⟩ := hx
    exact mem_iUnion.mpr ⟨i,lt_abs.mp hi⟩
  refine (measureReal_mono sub).trans ?_
  simpa only [Fintype.card_fin] using union_price
    (fun i : Fin n => {x : Fin n → ℝ | x i ∈ R})
    (fun i => (pull_real (projection N01 i) R).trans a)
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.score_tail
#print axioms SelfNormalized.PrepivotFailure.light_tail
