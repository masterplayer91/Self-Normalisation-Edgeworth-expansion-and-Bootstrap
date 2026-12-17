import HD44.RBlockCostsObservedPull
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows p p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

open TrialPoly (Arr Coord Spec basisVec covar marking marking_nn stretched)
variable {a₀ : ℝ} {f g : Spec p → ℝ} {z₀ : Spec p} {J : Slot p → ℝ} {jn : ∀ i, 0 ≤ J i}

open TrialPoly (pulse branching costPrice branching_lb branching_exponential pulse_sum_nn)
theorem obs_absorb (tu : 1 ≤ T) (bp : 1 ≤ B) (ne : I.Nonempty)
    (ha : 0 ≤ a) (r : Fin p) :
    (1+16*(∑ j ∈ I,pulse r a j)) *
      (branching T I.card ^ 4 * (B^I.card * |diagonal n D q t I|)) ≤
    obsCharge n D q t (costPrice T B) (pulse r a) I := by
  have cp := ne.card_pos
  have h : 16 * branching T I.card ^ 4 * B^I.card ≤ costPrice T B ^ I.card := by
    rw [costPrice,mul_pow,mul_pow,←pow_mul,Nat.mul_comm,pow_mul]
    have bn := zero_le_one.trans bp
    have ln := zero_le_one.trans (branching_lb tu I.card)
    have ex := branching_exponential tu cp
    have mx := le_self_pow₀ (show 1 ≤ (16:ℝ) by norm_num) cp.ne'
    gcongr
  have sn := pulse_sum_nn ha I r
  unfold obsCharge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (abs_nonneg _))
    (add_nonneg zero_le_one sn))
  have bn := zero_le_one.trans bp
  have z : 0 ≤ branching T I.card ^ 4 * (B^I.card * |diagonal n D q t I|) := by positivity
  linarith only [z]

theorem observed_marked (h : Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B) (hi : I.card ≤ order n p) (ne : I.Nonempty)
    (w : MinorWords n D q t I B) (r : Fin p) (ha : 0 ≤ a) :
    let d := projected q (mark r a) (mark_nn r ha)
    d.cost (0,cut n D q t) 4 true (observedBlock n D I) ≤
      obsCharge n D q t (costPrice T B) (pulse r a) I := by
  let d := projected q (mark r a) (mark_nn r ha)
  let z := ((0:Arr p),cut n D q t)
  have sm := observed_smooth h hi
  have lc := observed_restricted n D I
  have un := TrialPoly.word_cost_bound (J:=marking covar r a) (nn:=marking_nn covar r ha)
    loc d rfl sm lc (observed_words h hi w)
  have sn := pulse_sum_nn ha I r
  have nn : 0 ≤ 4 * ∑ j ∈ I,pulse r a j := by positivity
  have marked := d.mark_bound z nn (lc.local_mark q r ha) 4
  rw [show ((4:ℕ):ℝ) * (4 * ∑ j ∈ I,pulse r a j) =
       16 * ∑ j ∈ I,pulse r a j by ring] at marked
  exact marked.trans ((mul_le_mul_of_nonneg_left un (by positivity)).trans
    (obs_absorb loc.Ap bp ne ha r))

theorem observed_horizontal (h : Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B) (hi : I.card ≤ order n p) (ne : I.Nonempty)
    (words : MinorWords n D q t I B) (r : Fin p) (ha : 0 ≤ a) :
    let d := projected q (mark r a) (mark_nn r ha)
    Dsize n p * TrialPoly.horizontal d (0,cut n D q t) 2 (observedBlock n D I) ≤
      obsCharge n D q t (costPrice T B) (pulse r a) I * q^2 := by
  let d := projected q (mark r a) (mark_nn r ha)
  let z := ((0:Arr p),cut n D q t)
  let H := B^I.card * |diagonal n D q t I|
  have sm := observed_smooth h hi
  have lc := observed_restricted n D I
  have w : TrialPoly.StretchedWords n q (observedBlock n D I) z 3 H :=
    fun vs hv => observed_words h hi words vs (hv.trans (by decide))
  have child (i : Coord p) : d.cost z 2 false (along (basisVec i,(0:ℝ)) (observedBlock n D I)) ≤
      branching T I.card ^ 2 * (q^2 / Dsize n p * H) :=
    TrialPoly.word_cost_bound (J:=marking covar r a) (nn:=marking_nn covar r ha)
      loc d rfl (smooth_along sm _) (lc.along_axis _) (w.horiz sm loc.sp i)
  have sn := pulse_sum_nn ha I r
  have hn := (abs_nonneg _).trans w.val
  have dp := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have plain : TrialPoly.horizontal d z 2 (observedBlock n D I) ≤
      TrialPoly.markedHorizontal d z 2 (observedBlock n D I) :=
    sum_le_sum fun i _ => le_add_of_nonneg_right (mul_nonneg (d.fee_nn _ _) (d.pos z _ _ _))
  have hb := TrialPoly.horizontal_branch (J:=marking covar r a) (nn:=marking_nn covar r ha)
    d rfl (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) sn) (lc.local_mark q r ha) child lc (by positivity)
  have hh := TrialPoly.price_center (n:=n) (I:=I) (q:=q) loc.Ap sn hn
  norm_num only [Nat.cast_ofNat] at hb hh
  exact (mul_le_mul_of_nonneg_left (plain.trans hb) dp).trans
    (hh.trans (mul_le_mul_of_nonneg_right (obs_absorb loc.Ap bp ne ha r) (sq_nonneg q)))

end Observed
end Cubic
end Osc
end HD44.Six
