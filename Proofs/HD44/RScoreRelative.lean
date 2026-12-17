import HD44.RScoreMass
import HD44.RSectorFinal
import HD44.RMassScale
import HD44.RLiftControl
import HD44.GJetRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Winner (dot freq likelihood translated_mass)
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)}
variable {l t q η T α M κ K c b B C A H : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V}
variable {θ : V → Directions m} {z : Space m} {S : Set (Vec m)}

variable [NeZero n] [NeZero m] [NeZero p] {s : ℝ} {L : Fin k → Fin p → Params p}

def price (η T κ : ℝ) :=
  let c := TrialPoly.levelFloor T
  let B := sectorCost (4/κ) c (scaleFactor η T)
  ctrl c B * majorPrice c B (massFactor η T (4/κ))

theorem price_one (kp : 0 < κ) (η T : ℝ) : 1 ≤ price η T κ :=
  one_le_mul_of_one_le_of_one_le
    (ctrl_one _ (sectorCost_nn (by positivity) _ _)) (majorPrice_one ..)

theorem relative (kp : 0 < κ) (h : Central n D q η T α) (loc : Location n p q T)
    (lifts : ∀ I : Finset (Fin p), I.card ≤ order n p → Nonempty (Controlled D I (4/κ)))
    (sp : 0 < s) (qs : ∀ j,q ≤ scaleFactor η T*s*columnNorm D j)
    (axes : LaneSize L) (ks : k ≤ 6) (pr : price η T κ ≤ H) :
    Relative n D q α s L H := by
  intro I ne hi vs _ len _
  have ln := len.trans ks
  have bn : 0 ≤ 4/κ := by positivity
  have pn := zero_le_one.trans (price_one kp η T)
  obtain ⟨lift⟩ := lifts I hi
  have cp := TrialPoly.level_pos loc.Ap
  have cq := TrialPoly.location_lower loc
  have up := loc.sp.trans h.interior
  have cn := sectorCost_nn bn (TrialPoly.levelFloor T) (scaleFactor η T)
  have both (diag : Bool) :
      |jet (vs.map (unmarked q s L).axis) (if diag then directDiag D I else direct D I)
        (0,cut n D q α)| ≤ H^I.card * |diagonal n D q α I| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pn pr I.card) (abs_nonneg _))
    refine sector_jet lift h.gate.safeX bn cp cq sp (scaleFactor_one η loc.Ap) up
      (cut_scale h loc) qs axes diag vs pn ?_
    intro J θ S _ ms sm hz bd
    apply mass_control ms sm hz cp cq (card_pos.mpr ne) cn (massFactor_nn bn)
      (signed_below h loc bn ne lift J) (by simpa using ln)
    intro ws sub i
    obtain ⟨ls,hs,rfl⟩ := List.sublist_map_iff.mp sub
    by_cases hn : ls = []
    · subst ls
      simp [row,jet,hz,dot]
      positivity
    exact bd ls hn (hs.length_le.trans ln) i
  exact ⟨both true,both false⟩

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
