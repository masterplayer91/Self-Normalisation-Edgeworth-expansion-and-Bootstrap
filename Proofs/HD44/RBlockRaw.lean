import HD44.RBlockTransform
import HD44.RBlockSolve
import HD44.RBlockBump
import HD44.RBlockPot
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
namespace Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Steps
open Winner (dot freq)
open scoped Classical
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T b r a : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y D : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}
variable {I : Finset (Fin p)} {x₀ : Arr p} {F : Mat p} {ρ K H : ℝ}
open scoped ContDiff

open Tilt.Jet (Controlled massFactor massFactor_nn jet_near)

def systemPrice (T b : ℝ) := max (bumpPrice T) (b/levelFloor T^2)

theorem systemPrice_one (T b : ℝ) : 1 ≤ systemPrice T b :=
  (bumpPrice_one T).trans (le_max_left _ _)

def wordPrice (η T b : ℝ) :=
  ratioPrice (levelFloor T) b (massFactor η T b) (solvePrice (systemPrice T b))

theorem wordPrice_one (η T b : ℝ) : 1 ≤ wordPrice η T b :=
  ratioPrice_one _ _ _ (solvePrice_one (systemPrice_one T b))

theorem fixed_eq_hits (sd : safe D) (I : Finset (Fin p)) (r : ℝ) :
    (freq n).real (fixed D I r) = hits D r I := by
  unfold hits
  change (freq n).real _ = (freq n).real _
  congr 1
  ext z
  simp only [fixed,Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have pos : 0 < columnNorm D j := lt_of_le_of_ne (sqrt_nonneg _) (sd j).symm
  change _ ↔ r < |Tilt.col D j z / columnNorm D j|
  rw [abs_div,abs_of_pos pos,lt_div_iff₀ pos]

/-- The row count of the Gaussian factor may differ from the sample size.
All block estimates use only the lower level and a minor probability. -/
theorem block_raw (eq : scatterAt Y x₀ = gram D) (sd : safe D)
    (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (cp : 0 < levelFloor T) (cq : levelFloor T ≤ q)
    (qr : q ≤ r) (bn : 0 ≤ b) (ne : I.Nonempty) (L : Controlled D I b)
    (base : exp (-(massFactor η T b * I.card)*(1+q^2)) ≤ hits D r I)
    (vs : List (Option (Coord p))) (len : vs.length ≤ 4) :
    |jet (vs.map (stretched n p q)) (block Y x₀ I) (0,r)| ≤
      wordPrice η T b ^ I.card * |hits D r I| := by
  have qp := cp.trans_le cq
  have rp := qp.trans_le qr
  have hn : 0 ≤ hits D r I := measureReal_nonneg
  obtain ⟨E,sm,ez,rep,mv⟩ := block_transform eq sd rp qp L
  have xz : bumpEntry Y D x₀ r q (0,r) = 0 := by
    funext i j
    simp [bumpEntry,bump_zero eq sd rp]
  have sh : ContDiffAt ℝ ∞ (bumpEntry Y D x₀ r q) (0,r) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (bumpEntry_smooth eq sd rp q i)
  have size := fun i hi => liftRow_bound L q sd (i:=i) hi
  have g (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      |dot (liftRow L q i) (liftRow L q j)| ≤ systemPrice T b :=
    (Tilt.Jet.Score.cross_dot (size i hi) (size j hj)).trans
      ((div_le_div_of_nonneg_left bn (by positivity : 0 < levelFloor T^2)
        (pow_le_pow_left₀ cp.le cq 2)).trans (le_max_right _ _))
  rw [jet_near rep,abs_of_nonneg hn,←fixed_eq_hits sd I r]
  rw [←fixed_eq_hits sd I r] at base
  apply ratio_cost (fixed_meas D I r) sm ez cp cq ne bn (massFactor_nn bn) base size
    (solvePrice_one (systemPrice_one T b)) (by simpa using len)
  intro z us hs
  obtain ⟨v,sv,lin,repr⟩ := mv z
  obtain ⟨one,bd,_⟩ := envelope_root I (liftRow L q) z
  have le := hs.length_le
  rw [List.length_map] at le
  rw [jet_near repr]
  apply solve_bound (le.trans len) sv sh xz lin (systemPrice_one T b) one bd g
  intro ws hw i _ j _
  obtain ⟨ds,sub,rfl⟩ := List.sublist_map_iff.mp (hw.trans hs)
  exact (bump_bare eq sd nl cp cq qr ds (sub.length_le.trans len) i j).trans (le_max_left _ _)

end Counts.SparseRank.TrialPoly
end HD44.Six
