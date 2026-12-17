import HD44.ObsPolyLimits
import HD44.TrialPolySector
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


theorem event_regular [NeZero m] (sd : safe D) (reg : Tilt.Regular n D) :
    EventRegular n (gram D) := by
  intro r rp I hi
  obtain ⟨L⟩ := reg I hi
  have h : ContDiffAt ℝ ∞
      (fun z : Input p => ∑ σ : I → Bool,TrialPoly.sector (centerQ z) (shifted σ z) I σ)
      (gram D,r,0) := by
    apply ContDiffAt.sum
    intro σ _
    exact TrialPoly.sector_smooth L (center_smooth p).contDiffAt (shifted_smooth sd σ)
      center_symm (center_zero D r) (shifted_pos sd rp σ) σ
  refine h.congr_of_eventuallyEq ?_
  have c : ContinuousAt (fun z : Input p => z.2.1) (gram D,r,0) :=
    continuous_snd.fst.continuousAt
  filter_upwards [c.eventually (lt_mem_nhds rp)] with z hz
  exact signs_event z hz

theorem event_hits (ss : submatch (sym Q) I (localRows (sym Q) I))
    (pos : ∀ j,0 < sym Q j j) :
    hits (localRows (sym Q) I).2 r I = eventAt I (Q,r,0) := by
  unfold hits eventAt blockEvent
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr';intro j
  apply forall_congr';intro hj
  have d : columnNorm (localRows (sym Q) I).2 j = √(sym Q j j) := by
    rw [norm_gram,ss _ hj _ hj]
  simp only [linCol,d,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
    lt_div_iff₀ (Real.sqrt_pos.mpr (pos j)),append,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,
    zero_mul,add_zero]

theorem block_regular [NeZero m] (sd : safe D) (reg : Tilt.Regular n D) :
    BlockRegular n (gram D) := by
  intro r rp I hi
  obtain ⟨L⟩ := reg I hi
  let F := fun z : (CovArray p × ℝ) × ℝ => (gram D+z.1.1,z.2,(0:Params p))
  let a := ((0:CovArray p × ℝ),r)
  have sf : ContDiffAt ℝ ∞ F a :=
    (contDiffAt_const.add contDiffAt_fst.fst).prodMk
      (contDiffAt_snd.prodMk contDiffAt_const)
  have fe : F a = (gram D,r,0) := by simp [F,a]
  have he : ContDiffAt ℝ ∞ (eventAt I) (F a) := by
    rw [fe]; exact event_regular sd reg _ rp _ hi
  have h := he.comp a sf
  let G := centerQ ∘ F
  have sq : ContDiffAt ℝ ∞ G a := (center_smooth p).contDiffAt.comp a sf
  have at0 : G a = gram D := by rw [show G a = centerQ (F a) from rfl,fe,center_zero]
  have sub := TrialPoly.local_submatch L sq (fun z => center_symm (F z)) at0
  have pos : ∀ᶠ z in 𝓝 a,∀ i,0 < G z i i := by
    rw [Filter.eventually_all]
    intro i
    have c := (contDiffAt_pi.mp (contDiffAt_pi.mp sq i) i).continuousAt
    apply c.eventually
    apply lt_mem_nhds
    dsimp only
    rw [at0,←Real.sqrt_pos,←norm_gram]
    exact lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (sd i))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [sub,pos] with z hz hp
  exact event_hits (Q:=gram D+z.1.1) hz hp

end Observed
end Cubic
end Osc
end HD44.Six
