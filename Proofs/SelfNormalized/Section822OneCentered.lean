import SelfNormalized.Section822OneNoise
import SelfNormalized.Section822OneWeighted

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η:ℝ}

open Trilinear

/-- Both fitted laws at arbitrary positive radii. The second comparison
keeps the cubic multiplier fluctuation, under only fourth moments. -/
theorem two_pass4_centered
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) V (C*(logSize n p^3/n)) ∧
    ∀x w,∀t q:ℝ,0<t → s≤t → |t|≤L*√(logSize n p) →
      0<q → s≤q → |q|≤L*√(logSize n p) →
      |leftFit ν x t-fullFormula P A x t|+
      |leftFit ν (resample x w) q-centeredFormula P A x w q| ≤ V (x,w):=by

  obtain ⟨C,cp₀,h⟩:=two_pass4_noise wt match3 kp up cp gap ep eu mn L
  let K:=centeringPrice κ U L η M B
  have kn:0≤K:=by
    have :=price_nn kp U L
    unfold K centeringPrice sumBudget;positivity
  refine ⟨C+K,by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨V,cv,v⟩:=h n p P A data fac s sn cent
  have c :=Trilinear.weighted_charge (n:=n) wt data kp up mn ep A fac cent L
  have d:=cv.add c
  refine ⟨_,⟨d.meas,d.nn,d.int,d.est.trans ?_⟩,?_⟩
  · rw [add_mul]
    have d1:=logSize_ge_one n p
    have f:√(logSize n p)≤logSize n p:=Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans d1,by nlinarith⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sqrt_nonneg _) f 3) (Nat.cast_nonneg _)) kn)
  intro x w t q tp st tu qp sq qu
  have e:|noiseFormula P A x w q-centeredFormula P A x w q|≤weightedError A κ U L s x w:=by
    rw [noiseFormula,noise_split,centeredFormula,centeredCDF]
    exact (clamp_add ..).trans (weighted_distance data kp up A fac qu sn sq _ _)
  refine le_trans ?_ (add_le_add (v x w t q tp st tu qp sq qu) e)
  rw [add_assoc]
  exact add_le_add le_rfl (abs_sub_le ..)

#print axioms two_pass4_centered

end OrdinaryWildThreeHalves.EvenFit.One
