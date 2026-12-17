import HD44.ObsPolyDerivatives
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
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
variable {f : (Slot p → ℝ) → ℝ}
variable {ω : Weights p C} {Y : Rows n p}

/-- Fourth-order weighted incidence bounds on a single segment. The
majorizing array may depend on the sample, but not on the point along
the segment. -/
structure Fourth (P : RowLaw p) (Y : Rows n p) (ω : Weights p C)
    (j : Fin p) (q H : ℝ) (f : (Slot p → ℝ) → ℝ) where
  w : Quad p → ℝ
  nn : ∀ u,0 ≤ w u
  mass : ∑ u,w u ≤ H
  incidence : ∀ k, (∑ u,w u * countLab u k) ≤ H*(ω.w k + if k=j then 1 else 0)
  major : ∀ v ∈ unitSeg,∀ u, q * |entryD f (v • centered P Y) 4 u| ≤ w u

def fourthWeights (F : Fourth P Y ω j q H f) : Majorant ω j H where
  count := Fintype.card (Quad p)
  dir := (Fintype.equivFin (Quad p)).symm
  w i := F.w ((Fintype.equivFin (Quad p)).symm i)
  nn i := F.nn _
  mass := by rw [Equiv.sum_comp (Fintype.equivFin (Quad p)).symm]; exact F.mass
  incidence k := by
    rw [Equiv.sum_comp (Fintype.equivFin (Quad p)).symm (fun u => F.w u * countLab u k)]
    exact F.incidence k

theorem fourthLine (F : Fourth P Y ω j q H f) (qp : 0 ≤ q) (hv : v ∈ unitSeg)
    (hf : ContDiffAt ℝ 4 f (v • centered P Y)) :
    q * |iteratedDerivWithin 4 (fun t : ℝ => f (t • centered P Y)) unitSeg v| ≤
    ∑ i,(fourthWeights F).w i * shiftedProduct P Y (delta P n) ((fourthWeights F).dir i) := by
  unfold fourthWeights
  dsimp only
  rw [line_deriv hv hf le_rfl,
    Equiv.sum_comp (Fintype.equivFin (Quad p)).symm
      (fun u => F.w u * shiftedProduct P Y (delta P n) u)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) qp).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [abs_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.major v hv u) (abs_nonneg _)

theorem line_smooth (x : Slot p → ℝ) (hf : ∀ v ∈ unitSeg,ContDiffAt ℝ 4 f (v • x)) :
    ContDiffOn ℝ 4 (fun t : ℝ => f (t • x)) unitSeg := by
  let g : ℝ →L[ℝ] (Slot p → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  intro v hv
  exact ((hf v hv).comp v g.contDiff.contDiffAt).contDiffWithinAt

theorem observed_path (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (qp : 0 ≤ q)
    (hf : ∀ v ∈ unitSeg, ContDiffAt ℝ 4 f (v • centered P Y))
    (endpoint : f (centered P Y) = height Y j * cut n (trim Y) q (a - jetH q a Y))
    (F : Fourth P Y ω j q H f) :
    ∃ W : Majorant ω j (shiftMass ((1+4*M)^4) H),
      Nonempty (ObservedPath P Y q a ((face P n f).eval P Y) W) := by
  have kp : 0 ≤ (1+4*M)^4 := by positivity
  have h0 := hf 0 (show (0:ℝ) ∈ unitSeg from ⟨le_rfl,zero_le_one⟩)
  rw [zero_smul] at h0
  refine ⟨shiftedMajorant (fourthWeights F) kp,⟨⟨fun t => f (t • centered P Y),
    by simpa only [one_smul] using endpoint,(face_eval h0 P Y).symm,line_smooth _ hf,?_⟩⟩⟩
  intro v hv
  exact (fourthLine F qp hv (hf v hv)).trans
    (centered_cost P Y (fourthWeights F) kp (delta_four mn mom rs))

end Observed
end Cubic
end Osc
end HD44.Six
