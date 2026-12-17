import HD44.RBlockObservedSheets
import HD44.RBlockPayment
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

variable {A' B' : ℝ}


open TrialPoly (pulse)
variable {F : Counts.Mat p} {U V : ℝ}

def MinorSheetBounds (P : RowLaw p) (n : ℕ) [NeZero n] (M q a η T δ : ℝ)
    (W : Weights p C) (B U V : ℝ) :=
  ∀ D : Rows p p, withinChart P n M (gram D) → Central n D q η T a →
    ∀ I : Finset (Fin p), I.card ≤ order n p →
      (scatter P n 0 = gram D →
        let d := slotFrame (fun _ : Slot p => 0) (fun _ => le_rfl)
        √(Dsize n p) * sheetCharge P n q a d 0 2 I ≤
          q*U * obsCharge n D q a B (fun _ => 0) I) ∧
      (∀ Y : Rows n p, good P M 1 δ W Y → ∀ v ∈ unitSeg,
        scatter P n (v • centered P Y) = gram D →
        ∀ k : Fin p, ∀ s : ℝ, ∀ sn : 0 ≤ s, s * W.w k ≤ 1 →
          sheetCharge P n q a (slotFrame (mark k s) (mark_nn k sn)) (v • centered P Y) 3 I ≤
            V * obsCharge n D q a B (pulse k s) I)

/-- A common exponential majorant pays for all minor incidences.
The reserve parameter is external to the per-minor base B. -/
theorem sheets_of_minors (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Counts.Factor P F) (loc : Location n p q T)
    (pos : located p q η r K) (tiny : T*widthGram n p M 4 ≤ r/4)
    (rs : goalRate n p < window η M K T κ) (ac : a ∈ Set.Icc η (1-η))
    (bn : 0 ≤ B) (ba : B*fittedBase M T κ ≤ A) (ap : 1 ≤ A)
    (we : W.w = Counts.SparseRank.invoice F q A) (un : 0 ≤ U) (vn : 0 ≤ V)
    (mm : MinorSheetBounds P n M q a η T δ W B U V) :
    let H := Counts.price K T (B*fittedBase M T κ) + 1
    OriginSheets P n q a (U*H) ∧ LineSheets P n M q a δ W (V*H) := by
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  constructor
  · obtain ⟨D,e⟩ := line_factor P (0:Rows n p) (v:=0) ⟨le_rfl,zero_le_one⟩
    rw [zero_smul] at e
    have cl : withinChart P n M (gram D) := by
      rw [←e]
      exact close_zero mn law.mom reg.small
    have h := central_chart mn ep kp ku law loc pos tiny rs cl pa
    have pay := obs_payment_zero mn kp ku law fac loc reg cl h bn
    unfold OriginSheets
    dsimp only
    rw [←mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pay (mul_nonneg loc.sp.le un))
    simp only [sheetTotal,mul_sum]
    refine sum_le_sum fun k hk => sum_le_sum fun I hi => ?_
    have lim := (mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))
    exact (mm D cl h I lim).1 e
  intro Y ok j v hv k s sn hs
  obtain ⟨D,e,h⟩ := central_line mn ep kp ku law loc pos tiny rs ok.1 hv
  have cl := close_line mn law.mom reg.small ok.1 hv
  rw [e] at cl
  have hw : s * W.w k ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by split <;> norm_num : (0:ℝ) ≤ if k=j then 1 else 0)) sn).trans hs
  have pay := obs_payment mn kp ku law fac loc reg cl (h _ pa) bn ba ap we k sn hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left pay vn)
  simp only [sheetTotal,mul_sum]
  refine sum_le_sum fun l hl => sum_le_sum fun I hi => ?_
  have lim := (mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hl))
  exact (mm D cl (h _ pa) I lim).2 Y ok v hv e k s sn hw

end Observed
end Cubic
end Osc
end HD44.Six
