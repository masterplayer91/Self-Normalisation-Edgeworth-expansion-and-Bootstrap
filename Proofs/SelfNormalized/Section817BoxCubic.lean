import SelfNormalized.Section817BoxCost
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

open SelfNormalized.Specification (projectedGap)
open Section813
variable {k p n m:ℕ} {P:ProbabilityMeasure (Vec p)}
variable {M κ U L b ρ W s d:ℝ} {h:Vec p→ℝ}

def mainCost (k:ℕ) (W L M b ρ:ℝ) :=
  4*((1+(k:ℝ))^10*toll (6*W) (6*W) (L+2+2*M))*
    (fitIntegral k (contraction b ρ/2)+2*25^6)

def boxConstant (k:ℕ) (W L M b ρ:ℝ) (l u:Vec k):=
  mainCost k W L M b ρ * volume.real (rangeBox l u 1) +
    k*(2*stripCost k L b ρ)+4*k

theorem billing [NeZero n] [NeZero p] [NeZero k]
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (wo:1≤W) (ln:0≤L) (mn:0≤M)
    (bulk:26*k*logSize n p≤contraction b ρ/2*n)
    (sm:boxWidth n p k L ρ≤1) (l u:Vec k) :
    finalBill n p k W L M b ρ (boxWidth n p k L ρ) l u ≤
      boxConstant k W L M b ρ l u*(logSize n p^3/n):=by
  have cp:=contraction_pos bp rn ru
  have an:=amount_nn (n:=n) (p:=p) k wo ln mn
  have cn:0≤blockCost n p k W L M b ρ:=by
    unfold blockCost fitIntegral fitRate fitAbsorb;positivity
  have vv:volume.real (rangeBox l u (boxWidth n p k L ρ)) ≤
      volume.real (rangeBox l u 1):=measureReal_mono (Set.Icc_subset_Icc
      (fun j=>sub_le_sub_left sm (l j)) (fun j=>add_le_add le_rfl sm))
        isCompact_Icc.measure_lt_top.ne
  have z:=strip_bound ln ru bulk
  have y:=small_noise (n:=n) (p:=p) (k:=k) ln ru
  rw [finalBill]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left vv cn)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z
       (by norm_num: (0:ℝ)≤2)) (Nat.cast_nonneg k)))
       (mul_le_mul_of_nonneg_left y (by norm_num: (0:ℝ)≤2))).trans_eq ?_
  unfold blockCost amount boxConstant mainCost
  ring

theorem correlation_box_cubic [NeZero n] [NeZero p] [NeZero k] (nn:4≤n)
    (data:dataClass P M κ U) (cr:projectedGap P m b ρ)
    (J:Fin k ↪ Fin p) (km:k≤m) (H:Matrix (Fin p) (Fin p) ℝ) (g:ℝ)
    (bd:rhoEnergy M H / g^2 ≤ L * logSize n p)
    (bp:0<b) (rn:0≤ρ) (ru:ρ<1)
    (fit:2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n)
    (bulk:26*k*logSize n p≤contraction b ρ/2*n)
    (wo:1≤W) (ln:0≤L) (mn:0≤M) (sh:|s|≤W*√(logSize n p))
    (l u:Vec k) (sm:boxWidth n p k L ρ≤1):
    |rawBox n P J s (Section811.rowSumH (linH0Row n P H g)) l u -
      rawBox n P J s (fun _=>0) l u| ≤
      boxConstant k W L M b ρ l u*(logSize n p^3/n):=by
  exact (correlation_rectangle nn data cr J km H g bd bp rn ru fit bulk wo ln mn sh l u
    (width_positive ln ru)).trans (billing bp rn ru wo ln mn bulk sm l u)

end OrdinaryWildThreeHalves.EvenFit.Motion
