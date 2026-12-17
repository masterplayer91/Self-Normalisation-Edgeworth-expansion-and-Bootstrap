import SelfNormalized.Section821OneTilt
import SelfNormalized.Section822OneFull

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

/-- Both plug-in CDFs with the resampled linear response evaluated
on the uncentered squared-weight Gram score. -/
theorem two_pass4_noise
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
      |leftFit ν (resample x w) q-noiseFormula P A x w q| ≤ V (x,w):=by
  obtain ⟨C,cp₀,h⟩:=two_pass4_full wt match3 kp up cp gap ep eu mn L
  let K:=maskFactor κ U L*sumBudget U η (exp 4)*(2*recenterConst M B 0 0)
  have kn:0≤K:=by
    have :=mask_factor_nn kp U L
    unfold K sumBudget recenterConst varC;positivity
  refine ⟨C+K,by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨V,cv,v⟩:=h n p P A data fac s sn cent
  have bd:=recenter_tilt (n:=n) data wt kp up mn ep A fac cent (le_refl 0) (a:=0)
    (H:=0) (by simp) (C:=0) (by simp) (0:Fin p) L
  have y:Charge ((sample P n).prod (sample ν n))
      (fun z=>maskFactor κ U L*logSize n p*recenterBill A s z.1 z.2)
      (K*(logSize n p^2/n)):=by simpa [tiltedRows] using bd
  have d:=cv.add y
  refine ⟨_,⟨d.meas,d.nn,d.int,d.est.trans ?_⟩,?_⟩
  · rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (logSize_ge_one _ _) (by decide)) (Nat.cast_nonneg _)) kn)
  intro x w t q tp st tu qp sq qu
  refine le_trans ?_ (add_le_add (v x w t q tp st tu qp sq qu)
    (recenter_bound data kp up A fac x w qu sn sq))
  rw [add_assoc]
  exact add_le_add le_rfl (abs_sub_le ..)

#print axioms two_pass4_noise

end OrdinaryWildThreeHalves.EvenFit.One
