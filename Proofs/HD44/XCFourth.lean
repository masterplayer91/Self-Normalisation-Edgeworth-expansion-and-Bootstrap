import HD44.XCBounds
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}

open Steps Tilt.Jet
open TrialPoly (horizontal firstBudget frame Arr Coord Spec basisVec covar marking marking_nn stretched)
open TrialPoly (pulse branching costPrice branching_lb branching_exponential pulse_sum_nn)
variable {H S B : ℝ} {D : Rows p p} {x₀ : Slot p → ℝ}

theorem price_four (tu : 1 ≤ T) (sn : 0 ≤ S) (hn : 0 ≤ H) :
    Dsize n p * ((I.card:ℝ)^2 * ((1 + ((3:ℝ)+1)*(4*S)) *
       (branching T I.card ^ 3 * (q^2 / Dsize n p * H)))) ≤
      (1+16*S) * (branching T I.card ^ 4 * H) * q^2 := by
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have k : (I.card:ℝ)^2 ≤ branching T I.card := by
    unfold branching
    exact (le_mul_of_one_le_right (sq_nonneg _) tu).trans (le_add_of_nonneg_left (by norm_num))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k ?_) dp.le).trans_eq ?_
  · have h := zero_le_one.trans (branching_lb tu I.card)
    positivity
  · field_simp
    ring
theorem horizontal_four (h : Tilt.Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B) (hi : I.card ≤ order n p) (ne : I.Nonempty)
    (words : MinorWords n D q t I B) (r : Fin p) (ha : 0 ≤ a) :
    let d := projected q (Osc.Cubic.Observed.mark r a) (Osc.Cubic.Observed.mark_nn r ha)
    Dsize n p * TrialPoly.horizontal d (0,cut n D q t) 3 (observedBlock n D I) ≤
      obsCharge n D q t (costPrice T B) (pulse r a) I * q^2 := by
  let d := projected q (Osc.Cubic.Observed.mark r a) (Osc.Cubic.Observed.mark_nn r ha)
  let z := ((0:Arr p),cut n D q t)
  let H := B^I.card * |diagonal n D q t I|
  have sm := observed_smooth h hi
  have lc := observed_restricted n D I
  have w : TrialPoly.StretchedWords n q (observedBlock n D I) z 4 H :=
    fun vs hv => observed_words h hi words vs (hv.trans (by decide))
  have child (i : Coord p) : d.cost z 3 false (along (basisVec i,(0:ℝ)) (observedBlock n D I)) ≤
      branching T I.card ^ 3 * (q^2 / Dsize n p * H) :=
    TrialPoly.word_cost_bound (J:=marking covar r a) (nn:=marking_nn covar r ha)
      loc d rfl (smooth_along sm _) (lc.along_axis _) (w.horiz sm loc.sp i)
  have sn := pulse_sum_nn ha I r
  have hn := (abs_nonneg _).trans w.val
  have bn := zero_le_one.trans (branching_lb loc.Ap I.card)
  have dp := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have plain : TrialPoly.horizontal d z 3 (observedBlock n D I) ≤
      TrialPoly.markedHorizontal d z 3 (observedBlock n D I) :=
    sum_le_sum fun i _ => le_add_of_nonneg_right (mul_nonneg (d.fee_nn _ _) (d.pos z _ _ _))
  have hb := TrialPoly.horizontal_branch (J:=marking covar r a) (nn:=marking_nn covar r ha)
    d rfl (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) sn) (lc.local_mark q r ha) child lc (by positivity)
  have hh := price_four (n:=n) (I:=I) (q:=q) loc.Ap sn hn
  norm_num only [Nat.cast_ofNat] at hb hh
  exact (mul_le_mul_of_nonneg_left (plain.trans hb) dp).trans
    (hh.trans (mul_le_mul_of_nonneg_right (obs_absorb loc.Ap bp ne ha r) (sq_nonneg q)))

theorem minor_four (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D) (h : Tilt.Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B) (hi : I.card ≤ order n p)
    (jets : I.Nonempty → MinorWords n D q t I B) (r : Fin p) (ha : 0 ≤ a) :
    let y := (x₀,cut n D q t)
    let d := frame q (Osc.Cubic.Observed.mark r a) (Osc.Cubic.Observed.mark_nn r ha)
    let U := obsCharge n D q t (costPrice T B) (pulse r a) I
    d.cost y 4 true (rankMinor P n I) ≤ U ∧
      Dsize n p * TrialPoly.horizontal d y 3 (rankMinor P n I) ≤ U * q^2 := by
  dsimp only
  rcases eq_empty_or_nonempty I with e|ne
  · subst I
    have b : rankMinor P n ∅ = fun _ => 1 := by funext y; simp [rankMinor,hits]
    have hf : ∀ v : Osc.Cubic.Observed.Space p, along v (fun _ => 1) = fun _ => 0 := by
      intro v
      funext w
      rw [along,fderiv_const_apply,ContinuousLinearMap.zero_apply]
    rw [b,TrialPoly.constant_cost]
    simp [TrialPoly.horizontal,hf,Jet.Frame.zero_cost,obsCharge,diagonal_empty,sq_nonneg]
  rw [(observed_transfer eq h hi (Osc.Cubic.Observed.mark r a) (Osc.Cubic.Observed.mark_nn r ha) 4).1,
    (observed_transfer eq h hi (Osc.Cubic.Observed.mark r a) (Osc.Cubic.Observed.mark_nn r ha) 3).2]
  exact ⟨observed_marked h loc bp hi ne (jets ne) r ha,
    horizontal_four h loc bp hi ne (jets ne) r ha⟩

theorem minor_four_zero (eq : Osc.Cubic.Observed.scatter P n x₀ = gram D) (h : Tilt.Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B) (hi : I.card ≤ order n p)
    (jets : I.Nonempty → MinorWords n D q t I B) :
    let y := (x₀,cut n D q t)
    let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
    let U := obsCharge n D q t (costPrice T B) (fun _ => 0) I
    d.cost y 4 true (rankMinor P n I) ≤ U ∧
      Dsize n p * TrialPoly.horizontal d y 3 (rankMinor P n I) ≤ U * q^2 := by
  have a : Osc.Cubic.Observed.mark (0:Fin p) 0 = fun _ => 0 := by funext i;simp [Osc.Cubic.Observed.mark]
  have b : pulse (0:Fin p) 0 = fun _ => 0 := by funext i;simp [pulse]
  simpa only [a,b] using minor_four eq h loc bp hi jets (0:Fin p) (le_refl 0)
end HD44.Six.Counts.SparseRank.Pop
