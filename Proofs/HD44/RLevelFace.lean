import HD44.RLevelFaceBudget
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

/-- The fitted Fourier variable equals the signed linear statistic minus the
centered polynomial, even for the deterministic upper and lower shifts. -/
theorem faceScore_moved (Y : Rows n p) (q t H V b : ℝ) (s : Vec p) (w : Vec n) (j : Fin p) :
    faceScore Y (labels p) (coefficients n (chart Y q t)) s w j =
      s j * fitLinear Y j w - (moved Y q H V b (polynomial Y q t) j w -
        (boundAt (trim Y) q t j + b*columnShift Y q H V j)) := by
  rw [moved_eq,Uniform.Cubic.faceThreshold,Uniform.Cubic.shift,faceScore]
  ring

theorem faceScore_polynomial (Y : Rows n p) (q t : ℝ) (s : Vec p) (w : Vec n) (j : Fin p) :
    faceScore Y (labels p) (coefficients n (chart Y q t)) s w j =
      s j * fitLinear Y j w - (polynomial Y q t j w - boundAt (trim Y) q t j) := by
  simpa [moved] using faceScore_moved Y q t 0 0 0 s w j

def trialTaylor (Y : Rows n p) (q t : ℝ) (s θ d : Vec p) (y : ℝ)
    (ν : ProbabilityMeasure ℝ) :=
  MarkLF.lowerTaylor Y (signDir s θ) (signDir s d) y ν
    (MarkLF.faceCoef n (coefficients n (chart Y q t)) θ d y) faceLabels

/-- Cubic fitted face estimate. The Fourier transform and Taylor terms use
the actual coefficients, with no changes to the inactive coordinates. -/
theorem trial_face_estimate (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (gn : 0 ≤ G) (hn : 0 ≤ H) (bn : 0 ≤ B) :
    ∃ A g : ℝ, 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 → (∀ j, |s j| = 1) →
    ∀ y : ℝ, 0 ≤ y → y ≤ H*√(I.card:ℝ)*√(Dsize n p) →
    ∀ (q t C : ℝ) (ω : Weights p C), FaceBounds n (chart Y q t) I ω B →
    ‖faceWave Y (labels p) (coefficients n (chart Y q t)) s θ d y ν -
      trialTaylor Y q t s θ d y ν‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) +
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*y^2 + A*I.card) *
        ((1+(4+2*M)^2)*(I.card:ℝ)^4*(HD44.budget n 0 ω Y + ∑ j ∈ I,columnCost Y j)) := by
  obtain ⟨A,g,gp,τ,tt,b⟩ := MarkLF.face_estimate mn kp kn ln gn hn bn
  refine ⟨A,g,gp,τ,tt,?_⟩
  intro n p hn' hp' rate P Y std law des ν hv I ne io θ d s ht tp hd unit ss y yp yb
    q t C ω hb
  have h := b n p rate P Y std law des ν hv I ne io θ d s ht tp hd unit ss y yp yb
    (Term p) faceDegree faceDegree_pos faceDegree_le
    (activeCoef I (coefficients n (chart Y q t))) faceLabels (influence ω I)
    (influence_nn ω I) (activeCoef_mass hb bn) (activeCoef_incidence hb bn)
  rw [pad_labels,activeCoef_faceWave Y _ ht hd,activeCoef_faceCoef _ ht hd] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (face_budget ω Y ne M)
    (exp_pos _).le))

end HD44.Six.Counts.SparseRank.TrialPoly
