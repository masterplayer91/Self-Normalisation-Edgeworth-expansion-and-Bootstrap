import SelfNormalized.Section817BoxTransfer
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
variable {k p n m:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s d:ℝ} {h:Vec p→ℝ}

theorem blur_eq (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p) (s:ℝ)
    {R:Rows n p→ℝ} (rm:Measurable R) {v:ℝ≥0} (vp:v≠0) (l u:Vec k) (d:ℝ):
    blurred (draw P n) (trial J s R) l u v d=
      ∫y in rangeBox l u d,smoothed P J s v R y:=(jitter_mass P J s rm vp measurableSet_Icc).symm

def rawBox (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p) (s:ℝ)
    (R:Rows n p→ℝ) (l u:Vec k):=
    (draw P n).real {z | trial J s R z ∈ Set.Icc l u}

def finalBill (n p k:ℕ) (W L M b ρ d:ℝ) (l u:Vec k):=
  blockCost n p k W L M b ρ * volume.real (rangeBox l u d) +
    k*(2*strip b ρ (2*d) n)+2*noiseCost k (var n k L ρ (logSize n p)) d

/-- A probability bound for the paired observed block under a random
translation. There is no smoothing noise in the compared laws. The
volume factor is explicit and is not an intersection-probability factor. -/
theorem moved_rectangle [NeZero n] [NeZero p] [NeZero k] (nn:4≤n)
    (data:dataClass P M κ U) (cr:projectedGap P m b ρ) (sc:Score P h L)
    (J:Fin k ↪ Fin p) (km:k≤m)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n)
    (bulk:26*k*logSize n p≤contraction b ρ/2*n)
    (wo:1≤W) (ln:0≤L) (mn:0≤M) (sh:|s|≤W*√(logSize n p))
    (l u:Vec k) (dp:0<d):
    |rawBox n P J s (motion h) l u - rawBox n P J s (fun _=>0) l u| ≤
      finalBill n p k W L M b ρ d l u:=by
  let v:=var n k L ρ (logSize n p)
  have vp:v≠0:=var_pos (zero_lt_one.trans_le (logSize_ge_one n p)) ln ru
  have fin (d:ℝ):volume (rangeBox l u d)≠⊤:=isCompact_Icc.measure_lt_top.ne
  have bd (r:ℝ) (le:r≤d):
      |blurred (draw P n) (trial J s (motion h)) l u v r-
       blurred (draw P n) (base n J s) l u v r| ≤
      blockCost n p k W L M b ρ*volume.real (rangeBox l u d):=by
    unfold base
    rw [blur_eq P J s (motion_meas n sc.meas) vp, blur_eq P J s measurable_const vp]
    refine (block_mass nn data cr sc J km bp rn ru fit bulk wo ln mn sh _ (fin r)).trans ?_
    have cp:=contraction_pos bp rn ru
    have an:=amount_nn (n:=n) (p:=p) k wo ln mn
    have cn:0≤blockCost n p k W L M b ρ:=by
      unfold blockCost fitIntegral fitRate fitAbsorb;positivity
    apply mul_le_mul_of_nonneg_left _ cn
    exact measureReal_mono (Set.Icc_subset_Icc
      (fun j=>sub_le_sub_left le (l j)) (fun j=>add_le_add le_rfl le)) (fin d)
  have sf j q:=base_strip nn cr sc J (NeZero.pos k) km bp rn ru s j q (by positivity:0<2*d)
  have f:=remove (draw P n) (trial J s (motion h)) (base n J s) l u vp dp.le sf
    (bd d le_rfl) (bd (-d) (by linarith))
  simpa only [boxMass,rangeBox,sub_zero,add_zero] using f

open Section813
theorem correlation_rectangle [NeZero n] [NeZero p] [NeZero k] (nn:4≤n)
    (data:dataClass P M κ U) (cr:projectedGap P m b ρ)
    (J:Fin k ↪ Fin p) (km:k≤m) (H:Matrix (Fin p) (Fin p) ℝ) (g:ℝ)
    (bd:rhoEnergy M H / g^2 ≤ L * logSize n p)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n)
    (bulk:26*k*logSize n p≤contraction b ρ/2*n)
    (wo:1≤W) (ln:0≤L) (mn:0≤M) (sh:|s|≤W*√(logSize n p))
    (l u:Vec k) (dp:0<d):
    |rawBox n P J s (Section811.rowSumH (linH0Row n P H g)) l u -
      rawBox n P J s (fun _=>0) l u| ≤ finalBill n p k W L M b ρ d l u:=by
  have eq:motion (n:=n) (driver n P H g) = Section811.rowSumH (linH0Row n P H g):=
    funext fun x=>driver_eq x
  rw [←eq]
  exact moved_rectangle nn data cr (driver_score data bd) J km bp rn ru fit bulk wo ln mn sh l u dp

end OrdinaryWildThreeHalves.EvenFit.Motion
