import SelfNormalized.Section836Design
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

/-- Convert the ordinary, recalibrated event into a fixed threshold
except inside a strip. No continuity of a conditional quantile is used. -/
theorem decide_outside [NeZero n] [NeZero p] (tr : ThreeTrials ν x N s f u T e h)
    (el : 0 < γ) (al : γ ≤ g) (au : g ≤ 1-γ) (ep : 0 < e)
    (fp : 0 < f) (limit : |T|+5*e ≤ γ/2) (room : |g-T-u|+7*e ≤ h/2) :
    let score := maximum .upper x + (u+T-g)/f
    7*e < |f*(score-s)| → (wildDouble ν .upper x γ g ↔ score ≤ s) := by
  intro score away
  have scale : Scale γ g f u T e h := by
    refine ⟨el,ep,fp,?_,?_,room⟩
    · linarith only [al,limit,le_abs_self T]
    · linarith only [au,limit,neg_le_abs T]
  have win := tr.bands.local_fit.to_window scale score rfl
  rw [rule_identity]
  obtain ⟨lo,hi⟩ := win.sandwich
  rcases lt_or_gt_of_ne (show score ≠ s by
    intro e0
    rw [e0,sub_self,mul_zero,abs_zero] at away
    linarith) with q|q
  · have n := mul_neg_of_pos_of_neg fp (sub_neg.mpr q)
    rw [abs_of_neg n] at away
    exact iff_of_true (lo (by linarith only [away])) q.le
  have n := mul_pos fp (sub_pos.mpr q)
  rw [abs_of_pos n] at away
  exact iff_of_false (hi (by linarith only [away])) (not_le.mpr q)

def trialPrice (K η c L U V q : ℝ) := summationCost K η c L U+q+30+V

theorem trialPrice_ge (lb : 1 ≤ L) (qn : 0 ≤ q) (vn : 0 ≤ V) :
    30 ≤ trialPrice K η c L U V q := by
  have ln := zero_le_one.trans lb
  have h : 0 ≤ summationCost K η c L U := by
    unfold summationCost paddedCost genBudget; positivity
  unfold trialPrice; linarith only [h,qn,vn]

theorem measurable_impulse (w : Weights ι p) (l α : ℝ) (x : Rows n p) :
    Measurable (impulse w l α x) := by
  unfold impulse markTerm
  fun_prop

theorem sized_trials [NeZero n] [NeZero p] (law : dataClass Q M κ K)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl Q i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lo : η ≤ gaussianMaxCDF F s) (hi : gaussianMaxCDF F s ≤ 1-η)
    (short : s-l ≤ c/√(logSize 1 p)) (ls : l ≤ s)
    (wt : boundedWeights ν B) (match3 : (∫ z,z^3 ∂(ν:Measure ℝ)) = 1)
    (fp : 0 < f) (hn : 0 ≤ h) (room : 3*h ≤ 2*f*(s-l))
    (ap : 0 < a) (ta : |s|+h/f ≤ a)
    (lb : 1 ≤ L) (cl : C < L) (un : 0 ≤ U) (kn : 0 ≤ H)
    (vn : 0 ≤ V) (qn : 0 ≤ q) (E : Set (Fin n → ℝ))
    (rn : 0 ≤ r₀) (rd : r₀ ≤ logSize n p) (aa : α^2*r₀ ≤ A) (apos : 0 < A) :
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
    (∀ v ∉ E, |N v| ≤ h/2 → ∀ j : ℝ, |j| ≤ h →
      test (draw x v) (fun _ => 0) (s+j/f) (u+j+N v)) →
    (∀ j : ℝ, |j| ≤ h → test x (fun v => N v/f) (s+j/f) (u+j+T)) →
    ThreeTrials ν x N s f u T (trialPrice K η c L U V q*b) h := by
  intro D R r m ω b d I z N test rb bl h0 bad fit lower upper moved
  have dd : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le dd
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have rp : 0 < R := by unfold R;positivity
  have bp := rp.trans_le rb
  have ow := (joint_weights w law fac kp ep eu cn lo hi short ls (zero_le_one.trans lb) un).2.1
  have small := singleton_bounds lb
  have tiny : 16*b ≤ 1 := by linarith only [bl,small.2.2]
  obtain ⟨E',sub,be,sh⟩ := impulse_exception w wt match3 kn ow rfl
    (le_refl b) tiny bp rn rd aa apos fp h0 E bad
  have meas : Measurable N := measurable_const.mul (measurable_impulse ..)
  have cap : 26*R ≤ trialPrice K η c L U V q*b :=
    mul_le_mul (le_trans (by norm_num : (26:ℝ)≤30) (trialPrice_ge lb qn vn))
      rb rp.le (le_trans (by norm_num : (0:ℝ) ≤ 30) (trialPrice_ge lb qn vn))
  refine three_cutoffs w law fac kp ep eu cn lo hi short ls wt fp hn room ap ta
    meas lb cl un kn E' sh (rb.trans (bl.trans small.2.1)) (le_refl b)
    be cap (C₀:=V*b) (q:=q*b) ?_ ?_ lower ?_ moved
  · unfold trialPrice
    change _ + (30*R+V*b) ≤ _
    linarith only [rb]
  · intro y hy
    refine fit y (hy.imp_right ?_)
    rintro ⟨v,hv,t⟩
    exact ⟨v,fun z => hv (sub z),t⟩
  exact fun v hv => upper v (fun z => hv (sub z)) (sh v hv)
#print axioms sized_trials
#print axioms decide_outside
end OrdinaryWildThreeHalves.Calibration.Endpoints
