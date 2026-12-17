import Wild45.Consistency
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

/-- The two directions of the maximum, at one or two fits, and
the specified two-run extrapolation. No approximation hypotheses enter. -/
inductive Admissible : Rule → Prop
  | single (T : Target) {ν : ProbabilityMeasure ℝ} (m : Match ν) :
      Admissible (.single T ν)
  | doubleFit (T : Target) {ν : ProbabilityMeasure ℝ} (m : Match ν) :
      Admissible (.doubleFit T ν)
  | two : Admissible twoRun

theorem separated (ep : 0 < η) (eu : η < 1/2) {R : Rule} (r : Admissible R) :
    Separated R η := by
  cases r with
  | single T m =>
    exact separation_from_inputs ep eu m (single_consistent T m.weight ep)
      (single_expansion T m.weight ep)
  | doubleFit T m =>
    exact separation_from_inputs ep eu m (double_consistent T m.weight ep)
      (double_expansion T m.weight ep)
  | two =>
    exact separation_from_inputs ep eu actual_moments (two_consistent ep) (two_expansion η)

/-- Proposition 4.5 in the scalar experiment. The law belongs to one
fixed class, while the supremum is taken anew at each sample size. -/
theorem proposition_4_5_p1 (hq : q ∈ Set.Icc (3:ℝ) 6)
    (ep : 0 < η) (eu : η < 1/2) {R : Rule} (r : Admissible R) :
    ClassBounds q ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n:ℝ)^((1:ℝ)-q/2) ≤
        sSup ((fun Q => sSup ((fun a => |(sample Q n).real (event R η a n) - a|)
          '' Set.Icc η (1-η))) '' Family q) :=
  ⟨class_bounds (by linarith [hq.1]),lower_of_separated (by linarith [hq.1]) ep eu
    (separated ep eu r)⟩

def methods (ν : ProbabilityMeasure ℝ) : Set Rule :=
  {.single .upper ν, .doubleFit .upper ν, .single .absolute ν, .doubleFit .absolute ν, twoRun}

theorem all_methods (m : Match ν) {R : Rule} (r : R ∈ methods ν) : Admissible R := by
  simp only [methods,Set.mem_insert_iff,Set.mem_singleton_iff] at r
  rcases r with rfl|rfl|rfl|rfl|rfl
  · exact .single _ m
  · exact .doubleFit _ m
  · exact .single _ m
  · exact .doubleFit _ m
  · exact .two

theorem common_lower (hq : q ∈ Set.Icc (3:ℝ) 6)
    (ep : 0 < η) (eu : η < 1/2) {S : Set Rule} (fin : S.Finite)
    (adm : ∀ R ∈ S, Admissible R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ R ∈ S, c * rate q n ≤ worst q R η n := by
  induction S,fin using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,Eventually.of_forall fun _ _ h => False.elim h⟩
  | @insert R S _ _ ih =>
    obtain ⟨c,hc,lc⟩ := ih (fun L h => adm L (Set.mem_insert_of_mem _ h))
    obtain ⟨d,hd,ld⟩ := lower_of_separated (q:=q) (by linarith [hq.1]) ep eu
      (separated ep eu (adm R (Set.mem_insert _ _)))
    refine ⟨min c d,lt_min hc hd,?_⟩
    filter_upwards [lc,ld] with n cn dn
    have rp : 0 ≤ rate q n := by unfold rate; positivity
    intro L hL
    rcases Set.mem_insert_iff.mp hL with rfl|h
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) rp).trans dn
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) rp).trans (cn L h)

/-- For a fixed ordinary multiplier law, even the lower constant and
the eventual sample-size threshold can be chosen common to all five rules. -/
theorem proposition_4_5_five (hq : q ∈ Set.Icc (3:ℝ) 6)
    (ep : 0 < η) (eu : η < 1/2) (m : Match ν) :
    ClassBounds q ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ R ∈ methods ν,
      c * (n:ℝ)^((1:ℝ)-q/2) ≤ worst q R η n := by
  have fin : (methods ν).Finite := by
    unfold methods
    repeat' apply Set.Finite.insert
    exact Set.finite_singleton _
  exact ⟨class_bounds (by linarith [hq.1]),common_lower hq ep eu fin (fun _ h => all_methods m h)⟩

end Wild45

#print axioms Wild45.proposition_4_5_p1
#print axioms Wild45.proposition_4_5_five
