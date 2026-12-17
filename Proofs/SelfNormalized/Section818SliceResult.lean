import SelfNormalized.Section818SliceSum
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000
variable {n p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    {η a r : ℝ}

/-- Two rank laws, no empirical inverse. The same good set is used for
every dyadic layer. The conditional comparisons can use arbitrary laws
with atoms, and the distribution of the observed rank may have atoms too. -/
def sliceCertificate (E : Set (Rows n p)) (a r L d : ℝ) :=
  slices (sample P n) (sample ν n) (outerRank ν) (refittedRank ν) E a r L d ∧
  slices (sample P n) (sample ν n) (fun x => -outerRank ν x) (fun x w => -refittedRank ν x w)
    E (1-a) r L d

theorem guarded_slices (ep : 0 < η) (eu : η < 1) (good : guards P ν n η)
    (ha : a ∈ Icc η (1-η)) (rp : 0 < r)
    {E : Set (Rows n p)} (em : MeasurableSet E) {L : ℝ} (ln : 0 ≤ L)
    (dr : r ≤ η/2) (core : sliceCertificate P ν E a r L (η/2)) :
    |doubleCoverage (n:=n) P ν η a - a| ≤
       (1+2*L)*r + (sample P n).real Eᶜ := by
  let μ := sample P n
  let ξ := sample ν n
  let R := outerRank (n:=n) (p:=p) ν
  let F := refittedRank (n:=n) (p:=p) ν
  let S := doubleTest (n:=n) (p:=p) ν η a
  have sm : MeasurableSet S := double_test_meas ν a ep eu
  have fm : Measurable (Function.uncurry F) := by
    exact (outerRank_meas ν).comp (show Measurable (fun z : Rows n p × Vec n =>
      resample z.1 z.2) by unfold resample;fun_prop)
  have pos (x : Rows n p) : 0 ≤ R x := measureReal_nonneg
  have neg (x : Rows n p) : R x ≤ 1 := measureReal_le_one
  have cover (T : Set (Rows n p)) : μ.real T ≤ μ.real (T ∩ E) + μ.real Eᶜ := by
    apply le_trans _ (measureReal_union_le ..)
    exact measureReal_mono fun x hx => or_iff_not_imp_right.mpr fun h =>
      ⟨hx,Classical.byContradiction h⟩
  have low : μ.real S ≤ (a+(1+2*L)*r)+μ.real Eᶜ := by
    apply le_trans (cover S)
    refine add_le_add (rank_slices μ ξ R F (outerRank_meas ν) fm
      (fun x=>by linarith only [pos x]) neg (ep.le.trans ha.1) (by linarith only [ha.2,ep]) rp ln dr (sm.inter em) inter_subset_right ?_ core.1) le_rfl
    intro x hx h
    rcases accept_strict_second ν x ep eu hx.1 with xl|⟨_,z⟩
    · exact False.elim ((not_lt_of_ge h) ((low_guard P ν ep eu good x xl).trans_lt
        (ha.1.trans_lt (lt_add_of_pos_right _ rp))))
    · exact z
  have high : μ.real Sᶜ ≤ ((1-a)+(1+2*L)*r)+μ.real Eᶜ := by
    apply le_trans (cover Sᶜ)
    have lower : η ≤ 1-a := by linarith [ha.2]
    refine add_le_add (rank_slices μ ξ (fun x => -R x) (fun x w => -F x w)
      (outerRank_meas ν).neg fm.neg (fun x=>neg_le_neg (neg x)) (fun x => (neg_nonpos.mpr (pos x)).trans zero_le_one)
      (ep.le.trans lower) (by linarith only [ep,ha.1]) rp ln dr (sm.compl.inter em) inter_subset_right ?_ core.2) le_rfl
    intro x hx h
    by_cases xl : 1-η/2 ≤ R x
    · exact False.elim ((not_lt_of_ge h) ((high_guard P ν ep eu good x xl).trans_lt
        (lower.trans_lt (lt_add_of_pos_right _ rp))))
    have s : a ≤ weakSecondRank ν x := le_of_not_gt (fun bad => hx.1
      (weak_second_accept ν x ep eu (Or.inr ⟨lt_of_not_ge xl,bad⟩)))
    have eq : {w | -F x w < -R x} = {w | F x w ≤ R x}ᶜ := by ext;simp
    rw [strict,eq,measureReal_compl (measurableSet_le (refittedRank_meas ν x) measurable_const),
        measureReal_univ_eq_one]
    exact sub_le_sub_left s _
  rw [measureReal_compl sm,measureReal_univ_eq_one] at high
  change |μ.real S-a|≤_
  exact abs_le.mpr ⟨by linarith only [high],by linarith only [low]⟩

/-- A dimension-uniform reduction with a cubic price. Each second moment is
one-sided at a deterministic population cutoff. A fractional weight
allocates boundary atoms in the proof, with the original test unchanged. -/
theorem double_cubic_slices {M κ K B : ℝ} (kp : 0 < κ) (ord : κ ≤ K)
    (ep : 0 < η) (eu : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p]
      (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ),
      dataClass P M κ K → weightClass ν B → ∀ a ∈ Icc η (1-η),
      let r := logSize n p^3/n
      ∀ E : Set (Rows n p), MeasurableSet E → ∀ L : ℝ, 0 ≤ L →
      (r ≤ η/2 → sliceCertificate P ν E a r L (η/2)) →
      |doubleCoverage (n:=n) P ν η a-a| ≤ (C+2*L)*r + (sample P n).real Eᶜ := by
  let t := 3*η/4
  have tp : 0 < t := by unfold t;linarith
  have tu : t < 1/2 := by unfold t;linarith
  obtain ⟨D,dp,single⟩ := theorem_4_1_ordinary_wild_coverage M κ K B t kp ord tp tu
  let C := (4*D/η)^2
  have cp : 0 < C := by unfold C; positivity
  have ip : 0 < 2/η := by positivity
  refine ⟨C+1+2/η,by linarith,?_⟩
  intro n p _ _ P ν data weight a ha r E em L ln h
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have dp' := zero_lt_one.trans_le (logSize_ge_one n p)
  have rp : 0 < r := by unfold r; positivity
  by_cases small : D * rate n p ≤ η/4 ∧ r ≤ η/2
  · have ok (b : ℝ) (hb : b ∈ Icc t (1-t)) :
        |coverage (n:=n) P ν b-b| ≤ η/4 :=
      (single n p P ν data weight b hb).trans
        ((mul_le_mul_of_nonneg_left (min_le_right ..) dp.le).trans small.1)
    have g : guards P ν n η := by
      have l := (abs_le.mp (ok t ⟨le_rfl,by linarith⟩)).2
      have h' := (abs_le.mp (ok (1-t) ⟨by linarith,le_rfl⟩)).1
      unfold t at *
      exact ⟨by linarith only [l],by linarith only [h']⟩
    exact (guarded_slices P ν ep (by linarith) g ha rp em ln small.2 (h small.2)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) rp.le) le_rfl)
  · have a0 : 0 ≤ a := ep.le.trans ha.1
    have a1 : a ≤ 1 := ha.2.trans (sub_le_self _ ep.le)
    have x0 : 0 ≤ doubleCoverage (n:=n) P ν η a := measureReal_nonneg
    have x1 : doubleCoverage (n:=n) P ν η a ≤ 1 := measureReal_le_one
    have unit : |doubleCoverage (n:=n) P ν η a-a|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have big : 1 ≤ (C+1+2/η+2*L)*r := by
      rcases not_and_or.mp small with hsmall|hsmall
      · refine le_trans (b:=C*r) ?_ (mul_le_mul_of_nonneg_right (by linarith) rp.le)
        unfold r
        rw [←rate_squared,show C=(4*D/η)^2 from rfl,←mul_pow]
        apply one_le_pow₀
        rw [div_mul_eq_mul_div, le_div_iff₀ ep]
        linarith
      · refine le_trans (b:=2/η*r) ?_ (mul_le_mul_of_nonneg_right (by linarith) rp.le)
        rw [div_mul_eq_mul_div,le_div_iff₀ ep]
        linarith
    exact unit.trans (big.trans (le_add_of_nonneg_right measureReal_nonneg))

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
