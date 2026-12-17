import HD44.ObsPolyCosts
import HD44.TrialPolyPeak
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


variable {f : (Slot p → ℝ) → ℝ} {b₀ : Slot p → ℝ}

def fourthEntry (q : ℝ) (f : (Slot p → ℝ) → ℝ) (b₀ : Slot p → ℝ) (u : Quad p) :=
  q * |entryD f b₀ 4 u|

def FourthAt (ω : Weights p C) (j : Fin p) (q H : ℝ)
    (f : (Slot p → ℝ) → ℝ) (b₀ : Slot p → ℝ) :=
  (∑ u,fourthEntry q f b₀ u) ≤ H ∧
    ∀ k, (∑ u,fourthEntry q f b₀ u * countLab u k) ≤ H*(ω.w k + if k=j then 1 else 0)

def pointWeights (qp : 0 ≤ q) (h : FourthAt ω j q H f b₀) : Majorant ω j H where
  count := Fintype.card (Quad p)
  dir := (Fintype.equivFin (Quad p)).symm
  w i := fourthEntry q f b₀ ((Fintype.equivFin (Quad p)).symm i)
  nn _ := mul_nonneg qp (abs_nonneg _)
  mass := by rw [Equiv.sum_comp (Fintype.equivFin (Quad p)).symm];exact h.1
  incidence k := by
    rw [Equiv.sum_comp (Fintype.equivFin (Quad p)).symm
        (fun u => fourthEntry q f b₀ u * countLab u k)]
    exact h.2 k

theorem at_peak (qp : 0 ≤ q) (hv : v ∈ unitSeg)
    (hf : ContDiffAt ℝ 4 f (v • centered P Y))
    (h : FourthAt ω j q H f (v • centered P Y)) :
    q * |iteratedDerivWithin 4 (fun t : ℝ => f (t • centered P Y)) unitSeg v| ≤
    ∑ i,(pointWeights qp h).w i * shiftedProduct P Y (delta P n) ((pointWeights qp h).dir i) := by
  unfold pointWeights
  dsimp only
  rw [line_deriv hv hf le_rfl,
    Equiv.sum_comp (Fintype.equivFin (Quad p)).symm
      (fun u => fourthEntry q f (v • centered P Y) u * shiftedProduct P Y (delta P n) u)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) qp).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [abs_mul,←mul_assoc]
  exact le_rfl

/-- Choose a single incidence certificate at the maximum of the scalar
fourth derivative, without pointwise maxima of individual tensor entries. -/
theorem path_at_peak (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (qp : 0 ≤ q)
    (hf : ∀ v ∈ unitSeg, ContDiffAt ℝ 4 f (v • centered P Y))
    (endpoint : f (centered P Y) = height Y j * cut n (trim Y) q (a - jetH q a Y))
    (four : ∀ v ∈ unitSeg, FourthAt ω j q H f (v • centered P Y)) :
    ∃ W : Majorant ω j (shiftMass ((1+4*M)^4) H),
      Nonempty (ObservedPath P Y q a ((face P n f).eval P Y) W) := by
  have kp : 0 ≤ (1+4*M)^4 := by positivity
  have h0 := hf 0 (show (0:ℝ) ∈ unitSeg from ⟨le_rfl,zero_le_one⟩)
  rw [zero_smul] at h0
  have hc := line_smooth _ hf
  obtain ⟨v,hv,mx⟩ := TrialPoly.fourth_peak hc
  let d := pointWeights qp (four v hv)
  refine ⟨shiftedMajorant d kp,⟨⟨fun t => f (t • centered P Y),
    by simpa only [one_smul] using endpoint,(face_eval h0 P Y).symm,hc,?_⟩⟩⟩
  intro u hu
  exact (mul_le_mul_of_nonneg_left (mx u hu) qp).trans
    ((at_peak qp hv (hf v hv) (four v hv)).trans
      (centered_cost P Y d kp (delta_four mn mom rs)))

end Observed
end Cubic
end Osc
end HD44.Six
