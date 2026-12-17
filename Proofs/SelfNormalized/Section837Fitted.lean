import SelfNormalized.Section837More
import SelfNormalized.Section837Intersection
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
open Base
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {Q : ProbabilityMeasure (Fin p → ℝ)}
variable {F : Matrix (Fin p) (Fin p) ℝ}
variable {b f h a q c l u e T U R r₀ C₀ : ℝ}
variable {N : (Fin n → ℝ) → ℝ}
variable {α g γ V : ℝ}


theorem change_level {z d : Fin p → ℝ} {v pay : ℝ} {P : (Fin n → ℝ) → ℝ}
    (h : IntersectionEstimate ν F x P z d m l t L U v (q*b))
    (err : |v-u| ≤ pay*b) :
    IntersectionEstimate ν F x P z d m l t L U u ((q+pay)*b) := by
  obtain ⟨g,hg,level,localB,globalB,tests⟩ := h
  refine ⟨g,hg,?_,localB,globalB,tests⟩
  rw [add_mul]
  exact (abs_sub_le _ v _).trans (add_le_add level err)

theorem fitted_trials [NeZero n] [NeZero p] (law : dataClass Q M κ K)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl Q i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lo : η ≤ gaussianMaxCDF F s) (hi : gaussianMaxCDF F s ≤ 1-η)
    (short : s-l ≤ c/√(logSize 1 p)) (ls : l ≤ s)
    (wt : boundedWeights ν B) (match3 : (∫ z,z^3 ∂(ν:Measure ℝ)) = 1)
    (fp : 0 < f) (hn : 0 ≤ h) (room : 3*h ≤ 2*f*(s-l))
    (ap : 0 < a) (ta : |s|+h/f ≤ a)
    (lb : 1 ≤ L) (cl : C < L) (un : 0 ≤ U) (kn : 0 ≤ H)
    (vn : 0 ≤ V) (qn : 0 ≤ q) (E : Set (Fin n → ℝ))
    (good : x ∉ originalBad M (logSize n p)) (rn : 0 < r₀) (rd : r₀ ≤ logSize n p)
    (aa : (f⁻¹*responseScale n Q F s r₀)^2*r₀ ≤ A) (apos : 0 < A) :
    let w := responseWeights n Q F s r₀
    let α := f⁻¹*responseScale n Q F s r₀
    let u := gaussianMaxCDF F s + gCorrection Q F x s
    let T := tCorrection Q F x s f⁻¹ ν
    let pay := responseScale n Q F s r₀ * translationCost B
    let D := logSize n p
    let R := D^3/n
    let r := D^3/(n:ℝ)^2
    let m := lastIndex (rate n p)
    let ω := jointWeights F l L U w
    let b := bill R H r ω x
    let d := feeCol r b x
    let I := ordinarySet (schedule L 10) d
    let z := halfWidth D C a h f b x
    let N := fun v => f*impulse w r₀ α x v
    let test := fun y P t v => IntersectionEstimate ν F y P z d m l t L U v (q*b)
    R ≤ b → b ≤ singletonLimit L →
    f*(6*√(markCharge B A*b/D)) ≤ h/2 →
    (sample ν n).real E ≤ 22*R →
    (∀ y, (y=x ∨ ∃ v ∉ E, y=draw x v) → Controlled ν x y I l (V*b) D B C) →
    (∀ j : ℝ, |j| ≤ h → test x (fun _ => 0) (s+j/f) (u+j)) →
    (∀ v ∉ E, v ∉ refitOut x D B → |N v| ≤ h/2 → ∀ j : ℝ, |j| ≤ h →
      test (draw x v) (fun _ => 0) (s+j/f) (gaussianMaxCDF F s+gCorrection Q F (draw x v) s+j)) →
    (∀ j : ℝ, |j| ≤ h → test x (fun v => N v/f) (s+j/f) (u+j+T)) →
    ThreeTrials ν x N s f u T (recenterPrice K η c L U V (q+pay)*b) h := by
  intro w α u T pay D R r m ω b d I z N test rb bl h0 bad fit lower upper moved
  have dd : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le dd
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have rp : 0 < R := by unfold R;positivity
  have bp := rp.trans_le rb
  have ow := (joint_weights w law fac kp ep eu cn lo hi short ls (zero_le_one.trans lb) un).2.1
  have small := singleton_bounds lb
  have tiny : 16*b ≤ 1 := by linarith only [bl,small.2.2]
  obtain ⟨E',sub,be,sh⟩ := impulse_exception w wt match3 kn ow rfl
    (le_refl b) tiny bp rn.le rd aa apos fp h0 E bad

  have meas : Measurable N := measurable_const.mul (measurable_impulse ..)
  have pay0 : 0 ≤ pay := mul_nonneg (responseScale_pos ..).le
    (by unfold translationCost centerCoef fourthFactor;positivity)
  have fee := recenterPrice_ge (K:=K) (η:=η) (c:=c) (U:=U) lb (add_nonneg qn pay0) vn
  have cap : 38*R ≤ recenterPrice K η c L U V (q+pay)*b :=
    mul_le_mul (le_trans (by norm_num : (38:ℝ)≤42) fee)
      rb rp.le (le_trans (by norm_num : (0:ℝ) ≤ 42) fee)
  have bad' : (sample ν n).real (E' ∪ refitOut x D B) ≤ 38*R :=
    (measureReal_union_le ..).trans
      ((add_le_add be (refitOut_prob wt x)).trans (le_of_eq (by unfold R D;ring)))
  refine recenter_cutoffs w law fac kp ep eu cn lo hi short ls wt fp hn room ap ta meas
    lb cl un kn (E' ∪ refitOut x D B) (fun v hv => sh v (fun z => hv (Or.inl z)))
    (rb.trans (bl.trans small.2.1)) (le_refl b)
    bad' cap (C₀:=V*b) (q:=(q+pay)*b) ?_ ?_ ?_ ?_ ?_
  · unfold recenterPrice
    change _ + (42*R+V*b) ≤ _
    linarith only [rb]
  · intro y hy
    refine fit y (hy.imp_right ?_)
    rintro ⟨v,hv,t⟩
    exact ⟨v,fun z => hv (Or.inl (sub z)),t⟩
  · intro j hj
    exact change_level (lower j hj) (by rw [sub_self,abs_zero];exact mul_nonneg pay0 bp.le)
  · intro v hv j hj
    have ve : v ∉ E' := fun z => hv (Or.inl z)
    refine change_level (upper v (fun z => ve (sub z)) (fun z => hv (Or.inr z)) (sh v ve) j hj) ?_
    have ne : N v = EvenFit.One.Trilinear.centeredCDF Q F x v s - EvenFit.One.fullCDF Q F x s := by
      have e := displacement_eq w (effective_match rn f⁻¹ s x Q F) v
      change f*impulse w r₀ (f⁻¹*responseScale n Q F s r₀) x v = _
      rw [←e,←mul_assoc,mul_inv_cancel₀ fp.ne',one_mul]
    have cv := refitted_bound (P:=Q) (F:=F) (s:=s) (l:=r₀) dd good
      (v:=v) (B:=B) (fun z => hv (Or.inr z)) kn ow (le_refl b) rb rn rd
    unfold u pay
    rw [ne,mul_assoc]
    refine le_trans (le_of_eq ?_) cv
    congr 1
    ring
  intro j hj
  exact change_level (moved j hj) (by rw [sub_self,abs_zero];exact mul_nonneg pay0 bp.le)
#print axioms fitted_trials
end OrdinaryWildThreeHalves.Calibration.Endpoints
