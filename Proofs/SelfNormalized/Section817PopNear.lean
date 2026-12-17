import SelfNormalized.Section817PopMSE

/-! Use three deterministic ranks to localize the crossings. -/
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.ShortBand
open EmpiricalCube ShiftedInversion FixedDimension
open Experiments Specification WildCube WildCube.Observed
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
variable {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
set_option maxHeartbeats 2400000
theorem error_minus_crossing_margin {ε U:ℝ} (eu:0<ε) (un:0≤U)
    (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P → momentBound P (4+ε) U →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ a ∈ Icc η (1-η), |signedError ν n P a -
        crossing ν n P a (factorRadius A a)| ≤ C * ((logSize n p)^3/n) := by
  obtain ⟨C,S,cp,sp,H⟩ := OrdinaryWildThreeHalves.Section811.Bridge.logfree_rect eu un h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_lo h.gap_hi
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data extra fac a ha
  have eq := reference_level P A data.std fac h.eta_pos ha
  have r := H n p P A data.std extra data.spectrum fac data.gap (cube (factorRadius A a)) (cube_rectangle _)
  rw [cube_expansion,eq] at r
  rw [error_identity ν n P (h.eta_pos.trans_le ha.1)
    (show a < 1 by linarith [ha.2,h.eta_pos]) (factorRadius A a), add_sub_cancel_right]
  exact r.trans (mul_le_mul_of_nonneg_left (OrdinaryWildThreeHalves.Section811.Bridge.ell_to_D n p) cp.le)

theorem near_expansion_margin {ε U:ℝ} (eu:0<ε) (un:0≤U) (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P → momentBound P (4+ε) U →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → ∀a∈Icc η (1-η),∀d:ℝ,0<d→d≤η/2→
    |signedError ν n P a-nearCross ν n P A a d|≤ C*((logSize n p)^3/n)/d^2:=by
  obtain ⟨C,S,cp,sp,F⟩:=Replica.actual_mse_margin eu un h
  obtain ⟨J,T,jp,tp,H⟩:=error_minus_crossing_margin eu un h
  refine ⟨J+3*C,max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ P A data extra fac a ha d dp de
  have rp : 0 < (logSize n p)^3/n := by
    have pp := zero_lt_one.trans_le (logSize_ge_one n p)
    exact div_pos (pow_pos pp _) (by exact_mod_cast NeZero.pos n)
  have ep:=h.eta_pos
  have mse:PointwiseMSE (sample P n) ν (curve A) η (sqrt (C*((logSize n p)^3/n))):=by
    intro t ht
    rw [sq_sqrt (mul_nonneg cp.le rp.le)]
    exact F n p P A (data.restrict (le_max_left ..)) extra fac t ht
  have ref:Reference (curve A) η :=
    ⟨curve_mono A,curve_range A,fun z hz =>
      ⟨factorRadius A z,reference_level P A data.std fac (half_pos ep) hz⟩⟩
  obtain ⟨l,lo⟩:=ref.hits (a-d) ⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨r,hi⟩:=ref.hits (a+d) ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have u:=local_crossing ν P A ha dp de lo hi (reference_level P A data.std fac ep ha) mse
  rw [sq_sqrt (mul_nonneg cp.le rp.le)] at u
  have w:=H n p P A (data.restrict (le_max_right ..)) extra fac a ha
  apply (abs_sub_le _ _ _).trans ((add_le_add w u).trans _)
  rw [add_mul,add_div,mul_assoc 3]
  refine add_le_add ?_ le_rfl
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ dp.le (by linarith [h.eta_lt]))

theorem at_half_margin {ε U:ℝ} (eu:0<ε) (un:0≤U) (h:Parameters ν B η β M κ K b ρ):
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
    (A:Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P → momentBound P (4+ε) U →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → ∀a∈Icc η (1-η),
    |signedError ν n P a-nearCross ν n P A a (η/2)|≤ C*((logSize n p)^3/n):=by
  obtain ⟨C,S,cp,sp,H⟩:=near_expansion_margin eu un h
  have ep:=h.eta_pos
  refine ⟨C/(η/2)^2,S,by positivity,sp,?_⟩
  intro n p _ _ P A data extra fac a ha
  rw [div_mul_eq_mul_div]
  exact H n p P A data extra fac a ha _ (half_pos ep) le_rfl


end SelfNormalized.ShortBand
