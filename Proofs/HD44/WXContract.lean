import HD44.WXContractMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}

/-- Contract a uniform marked-word remainder, including its incidence
charges, against the full finite Taylor polynomial. -/
theorem core_contract (ne : I.Nonempty) (ln : 0 ≤ L) (hn : 0 ≤ H) (bn : 0 ≤ B)
    (cn : 0 ≤ C) (hb : FaceBounds n (TrialPoly.chart Y q t) I W B)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (hv : v ∈ innerBall n I H)
    (approx : (l : ℕ) → (Fin l → TrialPoly.Term p) → ℂ)
    (word : ∀ l < 4, ∀ f : Fin l → TrialPoly.Term p,
      Fintype.card (MarkLF.wordSlots faceDegree f) < 4 →
      ‖(∫ w, evenNoise Y (signDir s θ) (signDir s (extendI I v))
        (MarkLF.place faceLabels f) w ∂sample ν n) - approx l f‖ ≤
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2) * C^I.card *
        (colSum Y W I + MarkLF.labelFee Y (MarkLF.place faceLabels f))) :
    ‖coreTaylor Y q t s θ ν I v - contracted Y q t θ I v approx‖ ≤
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2) *
        contractPrice L H B C ^ I.card * colSum Y W I := by
  let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
  let E := exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2)
  have ep : 0 < E := exp_pos _
  have up : 0 < colSum Y W I := add_pos_of_pos_of_nonneg (budget_pos le_rfl W Y)
    (sum_nonneg fun _ _ => cc_nn _ _)
  obtain ⟨mass,cost⟩ := contract_mass ne ln hn bn hb ht tp hv
  let V := fun l f => coreWord Y (signDir s θ) (signDir s (extendI I v)) ν z faceLabels l f -
    contractedWord z approx l f
  have term : ∀ l < 4, ∀ f, ‖V l f‖ ≤ E*C^I.card*(1:ℝ)^l *
      ((∏ i, ‖z (f i)‖)*(colSum Y W I + ∑ i, MarkLF.labelFee Y (faceLabels (f i)))) := by
    intro l hl f
    unfold V coreWord contractedWord
    rw [one_pow,mul_one,←MarkLF.word_fee]
    split_ifs with h
    · rw [←mul_sub,norm_mul,norm_prod]
      exact (mul_le_mul_of_nonneg_left (word l hl f h) (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq
        (by unfold E; ring)
    · rw [sub_self,norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
        (add_nonneg up.le (MarkLF.fee_nn _ _)))
  have total := MarkLF.sum_words V (fun i => norm_nonneg (z i))
    (fun i => MarkLF.fee_nn Y (faceLabels i)) (by positivity : 0 ≤ B*(L+1+H)*I.card)
    (by positivity : 0 ≤ E*C^I.card) (zero_le_one : (0:ℝ) ≤ 1)
    up le_rfl mass cost term
  unfold coreTaylor coreSum contracted
  dsimp only
  rw [←sum_sub_distrib]
  simp_rw [←sub_div,←sum_sub_distrib]
  refine total.trans_eq ?_
  rw [contractPrice,mul_pow,←Real.exp_nat_mul,one_mul]
  unfold E
  rw [show 2*(B*(L+1+H)*I.card) = (I.card:ℝ)*(2*(B*(L+1+H))) by ring]
  ring

end HD44.Six.Counts.SparseRank.Tiles
