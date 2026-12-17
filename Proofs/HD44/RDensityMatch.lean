import HD44.RDensityPrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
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

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}


open Uniform.Cubic (lowDensity density_identity)
variable {R J U τ : ℝ}
open Uniform.Cubic (selectSigns select_abs)

/-- A spatial version of the signed matching problem. The error inequality
is tested at solutions of the covariance equation only. -/
theorem canonical_match
    (ctl : FaceControl M κ K L G H (markedFacePrice η T K (uniformPrice η T κ) M κ) A g τ)
    (gp : 0 < g) (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ W Y)
    (ba : uniformPrice η T κ*fittedBase M T κ ≤ B) (ap : 1 ≤ B) (we : W.w = invoice F q B)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (sp : 0 < σ) (su : σ^2*((I.card:ℝ)*Dsize n p) ≤ 1)
    (small : goalRate n p < (exp (√(Real.pi / min g 1)) ^ 2)⁻¹)
    (ln : 0 ≤ L) (pay : H^2 + L + 1 + R ≤ G)
    {S₁ : Set (I → ℝ)} {z C₁ : ℝ} {y : Vec p}
    (me : MeasurableSet S₁)
    (ref err : (I → Bool) → (I → ℝ) → ℝ)
    (ir : ∀ u, IntegrableOn (ref u) (Uniform.Cubic.orthant I y))
    (ie : ∀ u, IntegrableOn (err u) (Uniform.Cubic.orthant I y ∩ S₁))
    (room : ∀ x ∈ S₁, (2/κ)^2 * ∑ j : I,x j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (pt : ∀ u, ∀ x ∈ Uniform.Cubic.orthant I y ∩ S₁, ∀ θ, On θ I →
      Through Y I (selectSigns I u) θ (extendI I x) →
      ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      exp (-J*((I.card:ℝ)*Dsize n p)) +
        (spatialBudget Y W I θ (selectSigns I u) (extendI I x) ν q t M L R A g σ c₀ H +
        ‖innerDensity Y q t (selectSigns I u) θ (extendI I x) ν I σ c₀ H - (ref u x : ℂ)‖)
        ≤ err u x)
    (bd : |mass I y ref - z| + (∑ u,charge (Uniform.Cubic.orthant I y) S₁
      (fittedDensity Y (labels p) (coefficients n (chart Y q t)) ν I σ u) (ref u) (err u)) ≤ C₁) :
    LowMatch Y (labels p) (coefficients n (chart Y q t)) ν I σ y S₁ z C₁ L J c₀ := by
  refine ⟨me,ref,err,ir,ie,?_,bd⟩
  intro u x hx
  obtain ⟨θ,hon,th,up,nn,de⟩ := canonical_price ctl gp rate mn ep kp ku law fac loc lo rs
    pa ok ba ap we hv ne io (select_abs I u) sp su small ln pay c₀ x (room x hx.2)
  exact ⟨θ,hon,up,nn,(add_le_add le_rfl
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add de le_rfl))).trans
      (pt u x hx θ hon th up)⟩

end HD44.Six.Counts.SparseRank.Tiles
