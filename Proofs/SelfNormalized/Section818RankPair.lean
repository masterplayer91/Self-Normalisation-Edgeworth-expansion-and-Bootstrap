import SelfNormalized.Section818RankClip
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ)

def strict (x : Ω) := ξ.real {w | G x w < f x}

/-- One independent real data sample and one refitted multiplier sample.
The second copy always uses the original parent x. -/
def compare (x : Ω) (z : Ω × T) : ℝ :=
  {y | f y ≤ f x}.indicator (fun _ => (1:ℝ)) z.1 -
    {w | G x w < f x}.indicator (fun _ => (1:ℝ)) z.2

theorem compare_mean (fm : Measurable f) (gm : ∀ x, Measurable (G x)) (x : Ω) :
    (∫ z, compare f G x z ∂μ.prod ξ) = position μ f x - strict ξ f G x := by
  let A := {y | f y ≤ f x}
  let B := {w | G x w < f x}
  have am : MeasurableSet A := measurableSet_le fm measurable_const
  have bm : MeasurableSet B := measurableSet_lt (gm x) measurable_const
  have eqn : compare f G x =
      (A ×ˢ (Set.univ : Set T)).indicator (fun _=> (1:ℝ)) -
      ((Set.univ : Set Ω) ×ˢ B).indicator (fun _=> (1:ℝ)) := by
    funext z
    simp only [compare, A, B, Pi.sub_apply, indicator, Set.mem_prod, mem_univ,
      and_true,true_and]
  simp only [eqn,Pi.sub_apply]
  rw [integral_sub ((integrable_const _).indicator (am.prod MeasurableSet.univ))
    ((integrable_const _).indicator (MeasurableSet.univ.prod bm)),
    integral_indicator (am.prod MeasurableSet.univ),integral_indicator (MeasurableSet.univ.prod bm),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,measureReal_prod_prod,
    measureReal_prod_prod,measureReal_univ_eq_one,measureReal_univ_eq_one,
    mul_one,mul_one,one_mul,mul_one]
  rfl

/-- This signed product uses conditionally independent replicas.
Its expectation can be much smaller than the absolute crossing probability. -/
def pairPrice (a r : ℝ) :=
  ∫ x, kernel a r (position μ f x) *
    (∫ z, compare f G x z.1 * compare f G x z.2
      ∂(μ.prod ξ).prod (μ.prod ξ)) ∂μ

theorem pairPrice_eq (fm : Measurable f) (gm : ∀ x, Measurable (G x)) (a r : ℝ) :
    pairPrice μ ξ f G a r = cost μ f (strict ξ f G) a r := by
  unfold pairPrice cost
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_prod_mul (compare f G x) (compare f G x), compare_mean μ ξ f G fm gm, sq]


omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] in
theorem compensated (m : ℝ) (x : Ω) :
    (position μ f x - strict ξ f G x)^2 ≤
      2*((position μ f x-m)^2+(strict ξ f G x-m)^2) := by
  nlinarith only [sq_nonneg ((position μ f x-m)+(strict ξ f G x-m))]

variable {n p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    {η a r : ℝ}

theorem pair_upper (a r : ℝ) :
    pairPrice (sample P n) (sample ν n) (outerRank ν)
      (refittedRank ν) a r = costPlus P ν n a r :=
  pairPrice_eq _ _ _ _ (outerRank_meas ν) (refittedRank_meas ν) a r

theorem pair_lower (a r : ℝ) :
    pairPrice (sample P n) (sample ν n) (fun x => -outerRank ν x)
      (fun x w => -refittedRank ν x w) (1-a) r = costMinus P ν n a r := by
  rw [pairPrice_eq _ _ _ _ (outerRank_meas ν).neg (fun x => (refittedRank_meas ν x).neg)]
  have eqn : strict (sample ν n) (fun x : Rows n p => -outerRank ν x)
      (fun x w => -refittedRank ν x w) = fun x => 1-weakSecondRank ν x := by
    funext x
    have eq : {w | -refittedRank ν x w < -outerRank ν x} =
        {w | refittedRank ν x w ≤ outerRank ν x}ᶜ := by ext; simp
    rw [strict,eq,measureReal_compl (measurableSet_le (refittedRank_meas ν x) measurable_const),
      measureReal_univ_eq_one]
    rfl
  rw [eqn]
  rfl

/-- The exact coverage bound consumes only signed products of two
independent rank comparisons, evaluated at the actual observed rank. -/
theorem double_replica {M κ K B : ℝ} (kp : 0 < κ) (ord : κ ≤ K)
    (ep : 0 < η) (eu : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p]
      (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ),
      dataClass P M κ K → weightClass ν B → ∀ a ∈ Icc η (1-η),
      let r := logSize n p^3/n
      |doubleCoverage (n:=n) P ν η a - a| ≤ C*r +
        2 * max (pairPrice (sample P n) (sample ν n) (outerRank ν)
          (refittedRank ν) a r)
        (pairPrice (sample P n) (sample ν n) (fun x => -outerRank ν x)
          (fun x w => -refittedRank ν x w) (1-a) r) := by
  obtain ⟨C,cp,b⟩ := double_position (M:=M) (B:=B) kp ord ep eu
  refine ⟨C+1,by linarith,?_⟩
  intro n p _ _ P ν data wt a ha r
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have rp : 0 < r := by unfold r; positivity
  rw [pair_upper,pair_lower,add_mul,one_mul]
  exact b n p P ν data wt a ha r rp

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
