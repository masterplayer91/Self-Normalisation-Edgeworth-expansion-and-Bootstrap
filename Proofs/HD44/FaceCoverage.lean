import HD44.FaceDecision
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Finset (Fin p)} {e : Fin p → ℝ} {φ : Sheet p}

structure PopulationFaces (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a M T κ η δ B Z L : ℝ) where
  U : Correction.Faces n p
  empirical : Osc.Cubic.Empirical P Z U
  size : |tally n (popJet P n F q a)| ≤ η/2
  center : ∀ Y, good P M 1 δ ω Y →
    Correction.AtCenter q 1 L (a-jetH q a Y) U Y (budget n 0 ω Y)
  blocks : FaceEstimate (sample P n) (failures (obsNumer n p) U)
      n F q B T κ (goalRate n p) (fun _ => 0) (popApprox P n F q a)

theorem PopulationFaces.bound (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) (ep : 0 < η)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η (stepSize η) K) (r : Regime n p M κ)
    (ac : a ∈ Set.Icc η (1-η)) (bt : 2 ≤ B) (zp : 1+4*M ≤ Z)
    (sm : price K T (exp 4)*goalRate n p ≤ η/4)
    (pop : PopulationFaces P n F ω q a M T κ η δ B Z L) :
    |(sample P n).real (Correction.region pop.U) - a| ≤ layerPrice B K T * goalRate n p := by
  have pa : padded η (a-tally n (popJet P n F q a)) := central_shift ac
    (by rw [sub_right_comm,sub_self,zero_sub,abs_neg];exact pop.size)
  obtain ⟨_,eq⟩ := pop_diagonal_sum kp ku ep law fac loc pos r sm pa
  have u : popApprox P n F q a ∅ = 1 := by
    simp only [popApprox,addJet,popJet_empty,add_zero]
    exact diagonal_empty _
  have sum : ∑ j, expenses F q B j * (0:ℝ) ≤ goalRate n p := by
    simpa using (goal_pos (n:=n) (p:=p)).le
  have z := face_sum kp ku law fac loc bt le_rfl (fun _ => le_rfl) sum
    (obs_meas mn law loc zp pop.empirical) u pop.blocks
  unfold popApprox addJet at z
  rw [tally_add,eq,sub_add_cancel] at z
  have e : {x | failures (obsNumer n p) pop.U x = ∅} = Correction.region pop.U := by
    ext x
    exact none_iff _ _ _
  rwa [e] at z

def faceAllowance (C J M δ B K T L : ℝ) :=
  layerPrice B K T + (excConst C J 1 M δ + guardFee C L M)

theorem face_coverage (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q (locationCost η K))
    (lo : lowerChart P n M 4 q η) (gauss : p*gaussTail q ≤ locationCost η K)
    (pos : located p q η (stepSize η) K)
    (rs : goalRate n p < window η M K (locationCost η K) κ)
    (rl : goalRate n p < Mill.limit η M K)
    (rc : goalRate n p < Osc.Cubic.radius M Z (locationCost η K) b ρ)
    (sm : M*goalRate n p ≤ 1) (ps : price K (locationCost η K) (exp 4)*goalRate n p ≤ η/4)
    (tune : Correction.Tuning η M K 1 1 1 J L δ) (ac : a ∈ Set.Icc η (1-η))
    (ap : 2 ≤ A) (bt : 2 ≤ B) (zp : 1+4*M ≤ Z) (fl : fee M K (locationCost η K) κ ≤ L)
    (room : requiredWidth M K (locationCost η K) κ A H J < L)
    (cl : Osc.Cubic.cost M Z (locationCost η K) b ρ ≤ L)
    (dom : dominates ω) (cost : ∀ j, expenses F q A j ≤ ω.w j)
    (fit : Fits P n F ω q a M K (locationCost η K) κ A H J L δ)
    (pop : PopulationFaces P n F ω q a M (locationCost η K) κ η δ B Z L) :
    |coverage P (method (n:=n)) a - a| ≤
      faceAllowance C J M δ B K (locationCost η K) L * goalRate n p := by
  let bad := excluded P n M 1 δ q (η/4) ω
  let G := bad ∪ touched ω q (locationCost η K) L pop.U
  have cst := tune.constants
  obtain ⟨rs0,muSmall,lg⟩ := smallness mn (lt_min_iff.mp (lt_min_iff.mp rs).1).1
  have t := observed_tails tune.price law.mom law.std mn cst.eta rs0 muSmall gauss loc lo
  have bill := exceptional mn cst.kn cst.jp cst.dp law.mom sm rs0 ω t
  have guardCost := risk_paid mn bp ru law loc zp pop.empirical rc tune.lp cl ω
  have z := pop.bound mn kp ku cst.eta law fac loc pos (regime mn kp (lt_min_iff.mp rs).1)
    ac bt zp ps
  have dec (x) (ok : x ∉ G) : method x a ↔ x ∈ Correction.region pop.U := by
    have out : x ∉ bad := fun h => ok (.inl h)
    have goodx : good P M 1 δ ω x := of_not_not fun ng => out (Or.inl ng)
    have cmp := compare_good tune.price law.std mn cst.eta rs0 muSmall lg gauss loc lo dom out
    exact poly_decision mn kp ku law fac loc lo rs rl tune ac ap fl room goodx cost cmp fit
      (pop.center x goodx) (fun h => ok (.inr h))
  refine (HD44.event_bound (E:={x | method x a}) (G:=G) z dec).trans ?_
  unfold faceAllowance
  rw [add_mul,add_mul]
  exact add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add bill guardCost))

end SparseRank
end Counts
end HD44.Six
