import HD44.WMatch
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

open Uniform.Cubic (scaleB)
variable {V X Z sign r' : ℝ}


theorem local_fitted {target : ℝ}
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pa : padded η t) (ok : good P M 1 δ W Y)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (sn : 0 ≤ S) (hs : |sign| ≤ 1) (rq : |r'| * q ≤ 1)
    (cp : 0 < c₀) (rate : goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹)
    (bn : 0 ≤ B) (xn : 0 ≤ X) (zn : 0 ≤ Z)
    (cap : Z + comparisonCost η M T κ (B+X) ≤ A^2)
    (tile : OnTile Y W q t ν I κ σ c₀ R H T B)
    (sm : SmallBlur Y q t ν I κ σ c₀ R H X)
    (main : |evenCoreMass Y q t ν I κ 0 R H (fun i => center Y W q t S M sign i + r') -
      target| ≤ BlockCost F q I (colSum Y W I) Z +
        exp (-blockExponent n p I.card T κ)/4) :
    LowMatch Y (labels p) (coefficients n (chart Y q t)) ν I σ
      (fun i => center Y W q t S M sign i + r') (innerBall n I R) target
      (A^(2*I.card)*(colSum Y W I) * joint (table F q) I + exp (-blockExponent n p I.card T κ)/2)
      (spatialScale κ R) (frequencyBill R T κ) c₀ := by
  let z : Vec p := fun i => center Y W q t S M sign i + r'
  let U := innerBall n I R
  let ref := fun u => U.indicator (refWave Y q t ν I κ 0 c₀ H u)
  let err := spatialError n I (ballLoss R T κ) (B+X) (colSum Y W I) (gaussEnvelope Y I κ)
  let f := fittedDensity Y (labels p) (coefficients n (chart Y q t)) ν I σ
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  have refout : ∀ u,∀ x ∉ innerBall n I R, ref u x = 0 :=
    fun _ _ hx => Set.indicator_of_not_mem hx _
  have dn := mul_nonneg gaussCost_pos.le (zero_le_one.trans (thresholdPrice_one η M kp loc.Ap))
  obtain ⟨ie,ae⟩ := charge_all ne (add_nonneg bn xn) dn (colSum_nn Y W I) z f ref
    (gaussEnvelope Y I κ) (fun u => tile.1 u z) refout (fun u x => (exp_pos _).le)
    (envelope_price mn ep kp ku law fac loc lo rs pa ok ne io sn hs rq)
  refine ⟨ball_meas ..,ref,err,?_,ie,?_,?_⟩
  · intro u
    have i := innerDensity_integrable Y q t (selectSigns I u)
      (canonicalTilt Y I (selectSigns I u) κ).continuous hv 0 c₀ H R
    have hi : IntegrableOn (refWave Y q t ν I κ 0 c₀ H u) U := i.integrable.re
    exact (hi.integrable_indicator (ball_meas ..)).integrableOn
  · intro u x hx
    have eq : ref u x = refWave Y q t ν I κ 0 c₀ H u x := Set.indicator_of_mem hx.2 _
    rw [eq]
    exact unsmoothed tile sm ne bn xn u x hx.2
  · have eq : mass I z ref = _ := mass_ref mn kp law rg cl io hv ne cp rate q t R z
    rw [show (fun i => center Y W q t S M sign i + r') = z from rfl,eq]
    refine (add_le_add main ae).trans ?_
    rw [pow_mul]
    have a := block_add (F:=F) (q:=q) ne (colSum_nn Y W I) zn
      (cost_nn η M kp loc.Ap (add_nonneg bn xn)) cap
    unfold BlockCost comparisonCost at a
    unfold BlockCost
    linarith only [a]

end HD44.Six.Counts.SparseRank.Tiles
