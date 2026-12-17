import HD44.ObsPolyPartial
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
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open scoped ContDiff
open Counts.SparseRank.TrialPoly (branch_smooth firstCross)
variable {Q : CovArray p}

variable {x₀ : Slot p → ℝ}


theorem smooth_add (P : RowLaw p) (n : ℕ) (s : Slot p) :
    ContDiff ℝ ∞ (fun x => addCenter P n x s) :=
  contDiff_const.add (contDiff_apply ℝ ℝ s)

theorem smooth_scatter (P : RowLaw p) (n : ℕ) :
    ContDiff ℝ ∞ (scatter P n) := by
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  exact contDiff_const.add (((smooth_add P n _).add (smooth_add P n _)).div_const _)

theorem sym_scatter (P : RowLaw p) (n : ℕ) (x : Slot p → ℝ) :
    sym (scatter P n x) = scatter P n x := by
  funext i j
  simp only [sym,scatter,corr_symm P j i]
  ring

theorem sym_append (Q : CovArray p) (z : Params p) :
    sym (append Q z) = append (sym Q) z := by
  funext i j
  simp only [sym,append]
  ring

theorem smooth_append (P : RowLaw p) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : (Slot p → ℝ) × Params p => append (scatter P n z.1) z.2) := by
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  have a := (contDiff_pi.mp (contDiff_pi.mp (smooth_scatter P n) i) j).comp
    (contDiff_fst (F:=Params p))
  have b (k : Fin p) : ContDiff ℝ ∞ (fun z : (Slot p → ℝ) × Params p => z.2.1 k) :=
    (contDiff_apply ℝ ℝ k).comp contDiff_snd.fst
  have c (k : Fin p) : ContDiff ℝ ∞ (fun z : (Slot p → ℝ) × Params p => z.2.2 k) :=
    (contDiff_apply ℝ ℝ k).comp contDiff_snd.snd
  exact (a.add ((b i).mul (b j))).add ((c i).mul (c j))

def eventAt (I : Finset (Fin p)) (z : CovArray p × ℝ × Params p) :=
  blockEvent (localRows (sym z.1) I).2 I z.2.1 (append (sym z.1) z.2.2) z.2.2.1 z.2.2.2

def EventRegular (n : ℕ) (Q : CovArray p) : Prop :=
  ∀ r,0 < r → ∀ I : Finset (Fin p), I.card ≤ order n p →
    ContDiffAt ℝ ∞ (eventAt I) (Q,r,0)

theorem joint_response [NeZero m] (eq : scatter P n x₀ = gram D)
    (ctrl : Central n D q η T a) (sm : BlockRegular n (gram D)) (ev : EventRegular n (gram D))
    (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (fun z : (Slot p → ℝ) × Params p =>
      responseAt n (scatter P n z.1) q a I z.2) (x₀,0) := by
  let F := fun z : (Slot p → ℝ) × Params p => (append (scatter P n z.1) z.2,a)
  let r := fun z : CovArray p × ℝ => levelAt n (sym z.1) q z.2
  let t := (x₀,(0:Params p))
  have e : F t = (gram D,a) := by
    have h : append (gram D) 0 = gram D := by funext i j; simp [append]
    simp only [F,t,eq,h]
  have s : ContDiffAt ℝ ∞ r (F t) := by rw [e]; exact smooth_level_at ctrl sm
  have b := s.comp t (show ContDiffAt ℝ ∞ F t from
    (smooth_append P n).contDiffAt.prodMk contDiffAt_const)
  let G := fun z : (Slot p → ℝ) × Params p => (scatter P n z.1,(r ∘ F) z,z.2)
  have g : ContDiffAt ℝ ∞ G t :=
    ((smooth_scatter P n).contDiffAt.comp t contDiffAt_fst).prodMk (b.prodMk contDiffAt_snd)
  have ew : G t = (gram D,cut n D q a,0) := by
    change (scatter P n x₀, r (F t),(0:Params p)) = _
    rw [eq,e]
    simp only [r,sym_gram,level_gram]
  have hh : ContDiffAt ℝ ∞ (eventAt I) (G t) := by
    rw [ew]
    exact ev _ (ctrl.gate.qp.trans ctrl.interior) I hi
  have e' : (eventAt I ∘ G) = (fun z : (Slot p → ℝ) × Params p =>
      responseAt n (scatter P n z.1) q a I z.2) := by
    funext z
    dsimp only [Function.comp_def,eventAt,G,r,F,responseAt]
    rw [sym_append,sym_scatter]
  rw [←e']
  exact hh.comp t g


end Observed
end Cubic
end Osc
end HD44.Six
