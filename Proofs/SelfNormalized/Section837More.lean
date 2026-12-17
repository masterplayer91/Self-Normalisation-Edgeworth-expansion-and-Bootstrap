import SelfNormalized.Section837Refitted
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

/-- Joint reduction from local intersection estimates to (4).
The three target levels use exactly the same N. -/
theorem recenter_cutoffs [NeZero n] [NeZero p] (law : dataClass Q M κ K)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl Q i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lo : η ≤ gaussianMaxCDF F s) (hi : gaussianMaxCDF F s ≤ 1-η)
    (short : s-l ≤ c/√(logSize 1 p)) (ls : l ≤ s)
    (wt : boundedWeights ν B) (fp : 0 < f) (hn : 0 ≤ h)
    (room : 3*h ≤ 2*f*(s-l)) (ap : 0 < a) (ta : |s|+h/f ≤ a)
    (nm : Measurable N) (lb : 1 ≤ L) (cl : C < L) (un : 0 ≤ U) (kn : 0 ≤ H)
    (E : Set (Fin n → ℝ)) (shift : ∀ v ∉ E, |N v| ≤ h/2) :
    let D := logSize n p
    let R := D^3/n
    let r := D^3/(n:ℝ)^2
    let m := lastIndex (rate n p)
    let d := feeCol r b x
    let I := ordinarySet (schedule L 10) d
    let z := halfWidth D C a h f b x
    let test := fun y P t v => IntersectionEstimate ν F y P z d m l t L U v q
    R ≤ 1 →
    bill R H r (jointWeights F l L U w) x ≤ b →
    (sample ν n).real E ≤ 38*R → 38*R ≤ e →
    summationCost K η c L U*b + q + (42*R+C₀) ≤ e →
    (∀ y, (y=x ∨ ∃ v ∉ E, y=draw x v) → Controlled ν x y I l C₀ D B C) →
    (∀ j : ℝ, |j| ≤ h → test x (fun _ => 0) (s+j/f) (u+j)) →
    (∀ v ∉ E, ∀ j : ℝ, |j| ≤ h → test (draw x v) (fun _ => 0) (s+j/f) (u+j+N v)) →
    (∀ j : ℝ, |j| ≤ h → test x (fun v => N v/f) (s+j/f) (u+j+T)) →
    ThreeTrials ν x N s f u T e h := by
  intro D R r m d I z test small limit bad eb budget fit lower upper shifted
  have dd : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le dd
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have rp : 0 < R := by unfold R;positivity
  have ln := zero_le_one.trans lb
  obtain ⟨_,_,g,hg⟩ := joint_weights w law fac kp ep eu cn lo hi short ls ln un
  obtain ⟨rb,dn,charge⟩ := fees (by unfold r;positivity : 0 ≤ r) kn rp.le
    (cover_nn (padded_nn F l) un)
    (fun k => show 0 ≤ schedule L 10 k by unfold schedule;positivity) hg g limit
  obtain ⟨mp,tail⟩ := order_rate small
  have left (j : ℝ) (hj : |j| ≤ h) : l ≤ s+j/f := by
    rw [←sub_le_iff_le_add',le_div_iff₀ fp]
    linarith only [room,hn,(abs_le.mp hj).1]
  have both (y : Rows n p) (P : (Fin n → ℝ) → ℝ) (pm : Measurable P) (j v : ℝ)
      (hj : |j| ≤ h) (testj : test y P (s+j/f) v) :
      paired ν y I z P (s+j/f) v (e-(42*R+C₀)) :=
    sum_both law fac kp ep eu cn lo hi short ls (left j hj) pm mp lb un
      (tail.trans rb) dn charge (le_sub_iff_add_le.mpr budget) testj
  refine controlled_three wt E bad eb fp hn fit shift room ap ta
    (narrow dd lb cl rb) (fun j _ => width_strict dp (rp.trans_le rb) ap x j)
    (e₁:=42*R+C₀) ?_ ?_ ?_ ?_
  · change 38*R+4*R+C₀ ≤ 42*R+C₀
    exact le_of_eq (by ring)
  · exact fun j hj => both x _ measurable_const j _ hj (lower j hj)
  · exact fun v hv j hj => both _ _ measurable_const j _ hj (upper v hv j hj)
  exact fun j hj => both x _ (nm.div_const f) j _ hj (shifted j hj)
def recenterPrice (K η c L U V q : ℝ) := summationCost K η c L U+q+42+V

theorem recenterPrice_ge (lb : 1 ≤ L) (qn : 0 ≤ q) (vn : 0 ≤ V) :
    42 ≤ recenterPrice K η c L U V q := by
  have ln := zero_le_one.trans lb
  have h : 0 ≤ summationCost K η c L U := by
    unfold summationCost paddedCost genBudget; positivity
  unfold recenterPrice; linarith only [h,qn,vn]


#print axioms recenter_cutoffs
end OrdinaryWildThreeHalves.Calibration.Endpoints
