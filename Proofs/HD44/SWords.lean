import HD44.SLinear
import HD44.SBump
import HD44.STransFinal
import HD44.SRatio
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c C M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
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

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows p p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}

namespace Canon
open TrialPoly (Coord basisVec liftRow fixed pulse)
open Winner (dot freq)
variable {d : ℕ} {L : Fin d → Fin p → Params p}

open TrialPoly (liftRow_bound fixed_eq_hits fixed_meas)
open TrialPoly.Ten (affinePrice affinePrice_one affine_bound)
open TrialPoly (levelFloor level_pos location_lower)

def systemPrice (T b : ℝ) := max (entryPrice T) (b/levelFloor T^2)
theorem systemPrice_one (T b : ℝ) : 1 ≤ systemPrice T b :=
  (entryPrice_one T).trans (le_max_left _ _)

def wordPrice (η T b : ℝ) :=
  ratioPrice (levelFloor T) b (massFactor η T b) (affinePrice (systemPrice T b))
theorem wordPrice_one (η T b : ℝ) : 1 ≤ wordPrice η T b :=
  ratioPrice_one _ _ _ (affinePrice_one (systemPrice_one T b))

/-- Both shifted and unshifted events obey the same relative bound.
The factorization is only needed on the selected columns. -/
theorem mixed_words (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (loc : Location n p q T) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (bn : 0 ≤ b) (lift : ∀ J : Finset (Fin p), J.card ≤ order n p → Nonempty (Controlled D J b))
    (sl : LaneSize L) (diag : Bool) (I : Finset (Fin p)) (ne : I.Nonempty)
    (hi : I.card ≤ order n p) (vs : List (Axis p d)) (len : vs.length ≤ 10) :
    |jet (vs.map (vector n q L)) (gauss P n diag I) ((x₀,0),cut n D q a)| ≤
      wordPrice η T b ^ I.card * |diagonal n D q a I| := by
  obtain ⟨U⟩ := lift I hi
  have base := diagonal_below h loc bn ne U
  have sd := h.gate.safeX
  have cp := level_pos loc.Ap
  have cq := location_lower loc
  have qr := h.interior.le
  have rp := loc.sp.trans_le qr
  have hn : 0 ≤ diagonal n D q a I := measureReal_nonneg
  obtain ⟨E,sm,ez,rep,mv⟩ := block_transform eq sd rp loc.sp U diag
  have sh := Hentry_smooth eq nl rp q diag
  have xz := Hentry_zero eq nl rp q diag
  have ms := mentry_smooth eq nl rp q diag
  have mz := mentry_zero eq nl rp q diag
  have size := fun i hi => liftRow_bound U q sd (i:=i) hi
  have g (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      |dot (liftRow U q i) (liftRow U q j)| ≤ systemPrice T b :=
    (Jet.Score.cross_dot (size i hi) (size j hj)).trans
      ((div_le_div_of_nonneg_left bn (by positivity : 0 < levelFloor T^2)
        (pow_le_pow_left₀ cp.le cq 2)).trans (le_max_right _ _))
  rw [jet_near rep,abs_of_nonneg hn]
  unfold diagonal at base ⊢
  rw [←fixed_eq_hits sd I _] at base ⊢
  apply ratio_cost (fixed_meas D I _) sm ez cp cq ne bn (massFactor_nn bn) base size
    (affinePrice_one (systemPrice_one T b)) (by simpa using len)
  intro z us hs
  obtain ⟨v,sv,lin,repr⟩ := mv z
  obtain ⟨one,bd,_⟩ := envelope_root I (liftRow U q) z
  have le := hs.length_le
  rw [List.length_map] at le
  rw [jet_near repr]
  apply affine_bound (le.trans len) ne sv sh xz ms mz lin (systemPrice_one T b) one bd g
  · intro ws hw i _ j _
    obtain ⟨ds,sub,rfl⟩ := List.sublist_map_iff.mp (hw.trans hs)
    exact (Hentry_bound eq nl loc qr diag sl ds (sub.length_le.trans len) i j).trans (le_max_left _ _)
  · intro ws hw i _
    obtain ⟨ds,sub,rfl⟩ := List.sublist_map_iff.mp (hw.trans hs)
    exact (mentry_bound eq nl loc qr diag sl ds (sub.length_le.trans len) i).trans (le_max_left _ _)

end Canon
