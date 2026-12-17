import HD44.WXEvenCore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K L H g τ : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}

open Uniform.Cubic (sign_norm sign_on)
open TrialPoly (Coord)
open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ι : Type} [Fintype ι]
/-- Gaussian damping for each even multiplier word through three slots.
This includes both the empty word and the zero frequency. -/
theorem uniform_even_noise (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (hn : 0 ≤ H) :
    ∃ A g : ℝ, 0 ≤ A ∧ 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → (∀ j, |s j| = 1) →
    ∀ v ∈ innerBall n I H,
    ∀ (ι : Type) [Fintype ι] (j : ι → Coord p), Fintype.card ι < 4 →
      ‖∫ w, evenNoise Y (signDir s θ) (signDir s (extendI I v)) j w ∂sample ν n‖ ≤
        exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2) * A ^ I.card := by
  obtain ⟨g,gp,τ,tt,fitted⟩ := MarkLF.uniform_mixed mn kp kn ln (by norm_num : (1:ℝ) ≤ 3) H
  obtain ⟨τ',pp,h'⟩ := MarkLF.low_cut H L
  have an : 0 ≤ NoiseDecay.bound M K L := by unfold NoiseDecay.bound MarkLF.factorPrice; positivity
  refine ⟨NoiseDecay.bound M K L,g,an,gp,min τ (min τ' (Mill.limit 1 M K)),
    lt_min tt (lt_min pp (Mill.limit_pos _ _ _ mn)),?_⟩
  intro n p hn' hp' rate P Y std law des ν hv I ne io θ s ht tp ss v vmem ι fi j hc
  obtain ⟨r₁,r'⟩ := lt_min_iff.mp rate
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp r'
  have ord := (h' n p r₂ I ne io).2.2.1
  have reg := reg_of_limit mn zero_lt_one std r₃ des
  have pos := NoiseDecay.signed_word fitted r₁ hn reg std law hv ne io ord ht tp ss vmem j hc
  have neg := NoiseDecay.signed_word fitted r₁ hn reg std law hv ne io ord ht tp
    (s:=-s) (fun i => by simp [ss i]) vmem j hc
  have flip (d : Vec p) : signDir (-s) d = -signDir s d := by
    funext i
    simp only [signDir,Pi.neg_apply,mul_neg]
  have qneg (d : Vec p) : MarkLF.quadratic Y (-d) = MarkLF.quadratic Y d := by
    simp only [MarkLF.quadratic,Pi.neg_apply,neg_mul,mul_neg,neg_neg]
  rw [flip,flip,qneg] at neg
  rw [evenNoise_integral hv,norm_div]
  norm_num
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((norm_add_le ..).trans ((add_le_add pos neg).trans_eq (by ring)))

end HD44.Six.Counts.SparseRank.Tiles
