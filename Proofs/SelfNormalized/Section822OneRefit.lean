import SelfNormalized.Section820Dropout
import SelfNormalized.Section822OneTotal
import SelfNormalized.Section822OneDrop
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

open Drop

/-- Uniform nested control for deletion, with no dimension split in the
statement. The first-stage sample and both resampling laws are unaltered. -/
theorem refit_deletion4 {b₀ b:ℝ} (wt:weightClass ν B)
    (mn:0≤M) (up:0<U) (ep:0<η) (bp:0<b) (bu:b≤1/2)
    (op:0<b₀) (ou:b₀≤1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p))(A:Matrix (Fin p) (Fin p) ℝ),
      dataClass P M κ U →
      (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
      ∀s:ℝ,curve A s∈Icc η (1-η) →
      Charge ((sample P n).prod (sample ν n)) (refitDrop ν b₀ b s) (C*(logSize n p^3/n)):=by
  obtain ⟨z,hz⟩:=wt.2.2.exists
  have bn:0≤B:=(abs_nonneg _).trans hz
  obtain ⟨K,c,G,kp,cp,gp,gram⟩:=gram_lower (κ:=κ) (U:=U) wt mn
  let H:=centralDimension U (η/2)
  have hp:0<H:=zero_lt_one.trans_le (centralDimension_one ..)
  obtain ⟨δ,C,dp,cp',tail⟩:=spike_tail wt kp cp (centralOffset_nonneg U (η/2))
  let T:=C+H
  have tp:0<T:=by unfold T;positivity
  let a:=min b b₀
  have ap:0<a:=lt_min bp op
  have ab:a≤b:=min_le_left ..
  have ao:a≤b₀:=min_le_right ..
  let L:=Drop.stretch a B
  obtain ⟨F,fp,f⟩:=spike_total4 (M:=M) (κ:=κ) (U:=U) (L:=L) mn ap (ab.trans bu) tp.le
  let ρ:=deletionRadius4 (L^4*(exp (2*T)*M)) a
  let ε:=min δ ρ
  have pp:0<ε:=lt_min dp (deletionRadius4_pos (by positivity) ap)
  refine ⟨G+F+1/ε^2,by positivity,?_⟩
  intro n p _ _ P A data fac s cent
  let r:=logSize n p^3/n
  have d1:=logSize_ge_one n p
  have dp':=zero_lt_one.trans_le d1
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<r:=by unfold r;positivity
  have ch:=charge_event (n:=n) P ν b₀ b s
  refine ⟨ch.meas,ch.nn,ch.int,?_⟩
  by_cases fine:rate n p≤ε
  · have small:rate n p≤ρ:=fine.trans (min_le_right ..)
    have ru:rate n p≤1:=small.trans (min_le_left ..)
    obtain ⟨E,em,bad,gr⟩:=gram n p P data ru
    have cf:=f n p P data small
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity:0≤1/ε^2)) rp.le)
    apply spike_drop4 rp (by unfold r;rw [←rate_squared];exact pow_le_one₀ (positive_rate n p).le ru) gp.le wt em bad cf
    intro x w ew hw
    apply spike_sum_dominates ap ab ao bu ou bn tp.le ru x w hw
    intro j
    have snn:0≤spikePrice x j:=by
      unfold spikePrice
      exact sum_nonneg fun _ _=>by positivity
    by_cases big:H≤p
    · have lo:=central_above_envelope P A data fac up (half_pos ep)
        (Move.central_abs A ep cent).1 big
      have v:=tail n p (fine.trans (min_le_left ..)) x w j hw (gr (x,w) ew j) s lo
      have h:C≤T:=le_add_of_nonneg_right hp.le
      exact v.trans (mul_le_mul (mul_le_mul_of_nonneg_right h dp'.le)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h snn)) (exp_nonneg _) (by positivity))
    · have h:(p:ℝ)≤T:=(le_of_not_ge big).trans (le_add_of_nonneg_left cp'.le)
      refine (mul_le_of_le_one_right (Nat.cast_nonneg p) measureReal_le_one).trans (h.trans ?_)
      exact (le_mul_of_one_le_right tp.le d1).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp (mul_nonneg tp.le snn)))
  · refine ch.est.trans (measureReal_le_one.trans ?_)
    rw [←rate_squared]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity:0≤G+F)) (sq_nonneg _))
    rw [one_div,inv_mul_eq_div,one_le_div (by positivity:0<ε^2)]
    exact pow_le_pow_left₀ pp.le (le_of_not_ge fine) 2

end OrdinaryWildThreeHalves.EvenFit.One
