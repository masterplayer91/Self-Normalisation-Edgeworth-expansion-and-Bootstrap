import SelfNormalized.Section818RankOrder
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1300000
variable {n p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    {η a r : ℝ}

/-- The upper discrepancy tests a weak population rank against a strict
refit rank. The lower one interchanges the directions by reflection. -/
def costPlus (n : ℕ) (a r : ℝ) :=
  cost (sample P n) (outerRank ν) (strictSecondRank ν) a r

def costMinus (n : ℕ) (a r : ℝ) :=
  cost (sample P n) (fun x => -outerRank ν x) (fun x => 1-weakSecondRank ν x) (1-a) r

def guards (n : ℕ) (η : ℝ) :=
  coverage (n:=n) P ν (3*η/4) ≤ η ∧ 1-η ≤ coverage (n:=n) P ν (1-3*η/4)

theorem low_guard (ep : 0 < η) (eu : η < 1) (good : guards P ν n η)
    (x : Rows n p) (lo : outerRank ν x ≤ η/2) :
    position (sample P n) (outerRank ν) x ≤ η := by
  apply le_trans _ good.1
  exact measureReal_mono (fun y hy => rank_accept ν y (by linarith : 3*η/4 ≤ 1)
    (show outerRank ν y < 3*η/4 from lt_of_le_of_lt hy (by linarith)))

theorem high_guard (ep : 0 < η) (eu : η < 1) (good : guards P ν n η)
    (x : Rows n p) (hi : 1-η/2 ≤ outerRank ν x) :
    position (sample P n) (fun y => -outerRank ν y) x ≤ η := by
  let S := {y : Rows n p | outerRank ν y ≤ 1-3*η/4}
  have sm : MeasurableSet S := measurableSet_le (outerRank_meas ν) measurable_const
  have low : 1-η ≤ (sample P n).real S :=
    good.2.trans (measureReal_mono (fun y hy => accept_rank ν y (by linarith : 0 < 1-3*η/4) hy))
  have sub : {y | -outerRank ν y ≤ -outerRank ν x} ⊆ Sᶜ := by
    intro y hy h
    have he : outerRank ν x ≤ outerRank ν y := neg_le_neg_iff.mp hy
    have hx : outerRank ν y ≤ 1-3*η/4 := h
    linarith
  apply le_trans (measureReal_mono sub)
  rw [measureReal_compl sm,measureReal_univ_eq_one]
  linarith

theorem double_guarded (ep : 0 < η) (eu : η < 1) (good : guards P ν n η)
    (ha : a ∈ Icc η (1-η)) (rp : 0 < r) :
    |doubleCoverage (n:=n) P ν η a - a| ≤
       r + 2 * max (costPlus P ν n a r) (costMinus P ν n a r) := by
  let μ := sample P n
  let R := outerRank (n:=n) (p:=p) ν
  let S := doubleTest (n:=n) (p:=p) ν η a
  have sm : MeasurableSet S := double_test_meas ν a ep eu
  have pos (x : Rows n p) : 0 ≤ R x := measureReal_nonneg
  have low : μ.real S ≤ a+r + 2*costPlus P ν n a r := by
    refine rank_price μ R (outerRank_meas ν) (fun _ => measureReal_le_one)
      (strictSecondRank_meas ν) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
      sm rp (ep.le.trans ha.1) ?_
    intro x hx h
    rcases accept_strict_second ν x ep eu hx with xl|⟨_,z⟩
    · exact False.elim ((not_le_of_gt h) ((low_guard P ν ep eu good x xl).trans
        (ha.1.trans (le_add_of_nonneg_right rp.le))))
    · exact z
  have high : μ.real Sᶜ ≤ (1-a)+r + 2*costMinus P ν n a r := by
    have bounded (x : Rows n p) : -R x ≤ 1 := (neg_nonpos.mpr (pos x)).trans zero_le_one
    have rng (x : Rows n p) : 1-weakSecondRank ν x ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr measureReal_le_one,sub_le_self _ measureReal_nonneg⟩
    have lower : η ≤ 1-a := by linarith [ha.2]
    refine rank_price μ (fun x => -R x) (outerRank_meas ν).neg bounded
      (measurable_const.sub (weakSecondRank_meas ν)) rng sm.compl rp (ep.le.trans lower) ?_
    intro x hx h
    by_cases xl : 1-η/2 ≤ R x
    · exact False.elim ((not_le_of_gt h) ((high_guard P ν ep eu good x xl).trans
        (lower.trans (le_add_of_nonneg_right rp.le))))
    · exact sub_le_sub_left (le_of_not_gt (fun bad => hx
        (weak_second_accept ν x ep eu (Or.inr ⟨lt_of_not_ge xl,bad⟩)))) _
  rw [measureReal_compl sm,measureReal_univ_eq_one] at high
  change |μ.real S-a|≤_
  exact abs_le.mpr ⟨by linarith only [high,le_max_right (costPlus P ν n a r) (costMinus P ν n a r)],
    by linarith only [low,le_max_left (costPlus P ν n a r) (costMinus P ν n a r)]⟩

/-- For the original ordinary double calibration this estimate absorbs
the first-order accuracy of the one-sided rank entirely into a cubic
remainder. The two localized mean squares are the only extra price. -/
theorem double_position {M κ K B : ℝ} (kp : 0 < κ) (ord : κ ≤ K)
    (ep : 0 < η) (eu : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p]
      (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ),
      dataClass P M κ K → weightClass ν B → ∀ a ∈ Icc η (1-η), ∀ r : ℝ, 0 < r →
      |doubleCoverage (n:=n) P ν η a - a| ≤ C * (logSize n p^3/n) +
        r + 2 * max (costPlus P ν n a r) (costMinus P ν n a r) := by
  let t := 3*η/4
  have tp : 0 < t := by unfold t;linarith
  have tu : t < 1/2 := by unfold t;linarith
  obtain ⟨D,dp,single⟩ := theorem_4_1_ordinary_wild_coverage M κ K B t kp ord tp tu
  let C := (4*D/η)^2
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro n p _ _ P ν data weight a ha r rp
  have rt : 0 ≤ logSize n p^3/n := by rw [←rate_squared]; positivity
  by_cases small : D * rate n p ≤ η/4
  · have ok (b : ℝ) (hb : b ∈ Icc t (1-t)) :
        |coverage (n:=n) P ν b-b| ≤ η/4 :=
      (single n p P ν data weight b hb).trans
        ((mul_le_mul_of_nonneg_left (min_le_right ..) dp.le).trans small)
    have g : guards P ν n η := by
      have l := (abs_le.mp (ok t ⟨le_rfl,by linarith⟩)).2
      have h := (abs_le.mp (ok (1-t) ⟨by linarith,le_rfl⟩)).1
      unfold t at *
      exact ⟨by linarith only [l],by linarith only [h]⟩
    apply (double_guarded P ν ep (by linarith) g ha rp).trans
    rw [add_assoc]
    exact le_add_of_nonneg_left (mul_nonneg cp.le rt)
  · have a0 : 0 ≤ a := ep.le.trans ha.1
    have a1 : a ≤ 1 := ha.2.trans (sub_le_self _ ep.le)
    have x0 : 0 ≤ doubleCoverage (n:=n) P ν η a := measureReal_nonneg
    have x1 : doubleCoverage (n:=n) P ν η a ≤ 1 := measureReal_le_one
    have unit : |doubleCoverage (n:=n) P ν η a-a|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have big : 1 ≤ C*(logSize n p^3/n) := by
      rw [←rate_squared,show C=(4*D/η)^2 from rfl,←mul_pow]
      apply one_le_pow₀
      rw [div_mul_eq_mul_div, le_div_iff₀ ep]
      linarith
    have nn : 0 ≤ costPlus P ν n a r := cost_nn ..
    exact unit.trans (big.trans ((le_add_of_nonneg_right rp.le).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (nn.trans (le_max_left ..))))))

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
