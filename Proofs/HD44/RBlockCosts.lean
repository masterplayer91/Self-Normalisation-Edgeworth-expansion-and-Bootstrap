import HD44.RBlockCostsPrice
import HD44.RInterOutputAxis
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)}

open scoped ContDiff
open Steps Tilt.Jet
variable {g : Spec p → ℝ} {z : Spec p}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {a u : ℝ} {r : Fin p} {J : Coord p → ℝ} {nn : ∀ i,0 ≤ J i}

theorem block_empty (Y : Rows n p) (x₀ : Arr p) :
    block Y x₀ ∅ = fun _ => 1 := by
  funext z
  simp [block,hits]

theorem horizontal_constant (d : Frame (Option (Coord p)) (Spec p)) (z : Spec p)
    (k : ℕ) (a : ℝ) : markedHorizontal d z k (fun _ => a) = 0 := by
  have hf : ∀ v : Spec p, along v (fun _ => a) = fun _ => 0 := by
    intro v
    funext w
    rw [along,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  simp [markedHorizontal,hf,d.zero_cost]

/-- Convert the stretched, per-word derivative estimate to the full
marked fourth-order cost on the interpolation segment. -/
theorem segment_of_words (eq : scatterAt Y x₀ = gram D) (h : Tilt.Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B)
    (jets : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ vs : List (Option (Coord p)), vs.length ≤ 4 →
        |jet (vs.map (stretched n p q)) (block Y x₀ I) (0,cut n D q t)| ≤
          B^I.card * |diagonal n D q t I|) :
    SegmentBlocks Y D x₀ q t (costPrice T B) := by
  intro r a ha I hi
  rcases eq_empty_or_nonempty I with e|ne
  · subst I
    dsimp only
    rw [block_empty,constant_cost]
    simp [blockCharge,diagonal_empty]
  let d := frame q (marking covar r a) (marking_nn covar r ha)
  let z := ((0:Arr p),cut n D q t)
  have sm := block_smooth eq h.gate.safeX (h.gate.qp.trans h.interior) (h.reg I hi).some
  have lc := block_restricted Y x₀ I
  have un := word_cost_bound (J:=marking covar r a) (nn:=marking_nn covar r ha)
    loc d rfl sm lc (H:=B^I.card * |diagonal n D q t I|) (k:=4) (jets I ne hi)
  have sn := pulse_sum_nn ha I r
  have nn : 0 ≤ 4 * ∑ j ∈ I,pulse r a j := by positivity
  have marked := d.mark_bound z nn (lc.local_mark q r ha) 4
  rw [show ((4:ℕ):ℝ) * (4 * ∑ j ∈ I,pulse r a j) =
       16 * ∑ j ∈ I,pulse r a j by ring] at marked
  exact marked.trans ((mul_le_mul_of_nonneg_left un (by positivity)).trans
    (price_absorb loc.Ap bp ne ha r))

/-- The first horizontal derivative contributes q² / D. It is extracted
before summing the remaining branches, including all possible marks. -/
theorem center_of_words (eq : scatterAt Y 0 = gram D) (h : Tilt.Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B)
    (jets : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ vs : List (Option (Coord p)), vs.length ≤ 4 →
        |jet (vs.map (stretched n p q)) (block Y 0 I) (0,cut n D q t)| ≤
          B^I.card * |diagonal n D q t I|) :
    CenterBlocks Y D q t (costPrice T B) := by
  intro r a ha I hi
  rcases eq_empty_or_nonempty I with e|ne
  · subst I
    dsimp only
    rw [block_empty,horizontal_constant]
    simp [blockCharge,diagonal_empty,sq_nonneg]
  let d := frame q (marking covar r a) (marking_nn covar r ha)
  let z := ((0:Arr p),cut n D q t)
  let H := B^I.card * |diagonal n D q t I|
  have sm := block_smooth eq h.gate.safeX (h.gate.qp.trans h.interior) (h.reg I hi).some
  have lc := block_restricted Y 0 I
  have w : StretchedWords n q (block Y 0 I) z 3 H :=
    fun vs hv => jets I ne hi vs (hv.trans (by decide))
  have child (i : Coord p) : d.cost z 2 false (along (basisVec i,(0:ℝ)) (block Y 0 I)) ≤
      branching T I.card ^ 2 * (q^2 / Dsize n p * H) :=
    word_cost_bound (J:=marking covar r a) (nn:=marking_nn covar r ha)
      loc d rfl (smooth_along sm _) (lc.along_axis _) (w.horiz sm loc.sp i)
  have sn := pulse_sum_nn ha I r
  have hn := (abs_nonneg _).trans w.val
  have dp := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have hb := horizontal_branch (J:=marking covar r a) (nn:=marking_nn covar r ha)
    d rfl (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) sn) (lc.local_mark q r ha) child lc (by positivity)
  have hh := price_center (n:=n) (I:=I) (q:=q) loc.Ap sn hn
  norm_num only [Nat.cast_ofNat] at hb hh
  exact (mul_le_mul_of_nonneg_left hb dp).trans
    (hh.trans (mul_le_mul_of_nonneg_right (price_absorb loc.Ap bp ne ha r) (sq_nonneg q)))

end HD44.Six.Counts.SparseRank.TrialPoly
