import HD44.WXWords
import HD44.WXContract
import HD44.WXMass
import HD44.WXMeas
import HD44.WXEven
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


theorem contract_point (ne : I.Nonempty) (ln : 0 ≤ L) (hn : 0 ≤ H)
    (bn : 0 ≤ B) (cn : 0 ≤ X) (hb : FaceBounds n (TrialPoly.chart Y q t) I W B)
    (u : I → Bool) (z : I → ℝ) (v : I → ℝ) (fv : v ∈ innerBall n I H)
    (ht : On (canonicalTilt Y I (selectSigns I u) κ z) I)
    (th : Through Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ z) (extendI I z))
    (tp : ∑ j, (canonicalTilt Y I (selectSigns I u) κ z j)^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (word : ∀ l < 4, ∀ f : Fin l → TrialPoly.Term p,
      Fintype.card (MarkLF.wordSlots faceDegree f) < 4 →
      let s := selectSigns I u
      let θ := canonicalTilt Y I s κ z
      ‖(∫ w, evenNoise Y (signDir s θ) (signDir s (extendI I v))
          (MarkLF.place faceLabels f) w ∂sample ν n) - modelWord Y ν (amp Y I s θ v) l f‖ ≤
      exp (MarkLF.quadratic Y (signDir s θ)/2 - g*len I v^2) * X^I.card *
        (colSum Y W I + MarkLF.labelFee Y (MarkLF.place faceLabels f))) :
    let s := selectSigns I u
    let θ := canonicalTilt Y I s κ z
    ‖prefactor I θ (extendI I z) 0 v * coreTaylor Y q t s θ ν I v - modelWave Y q t ν I κ u z v‖ ≤
      contractPrice L H B X ^ I.card * colSum Y W I * gaussEnvelope Y I κ u z * exp (-g*len I v^2) := by
  intro s θ
  have c := core_contract ne ln hn bn cn hb ht tp fv (modelWord Y ν (amp Y I s θ v)) word
  unfold modelWave
  dsimp only
  rw [←mul_sub,norm_mul]
  apply (mul_le_mul (pre_weight _ _ _ _) c (norm_nonneg _) (exp_pos _).le).trans
  rw [sub_eq_add_neg,exp_add,←mul_assoc,←mul_assoc,←mul_assoc,weight_exact ht th]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,zero_mul,exp_zero,one_mul]
  unfold gaussEnvelope
  ring_nf
  exact le_rfl

theorem local_word (hv : ν = W₁ ∨ ν = W₂)
    (j : ι → Coord p) (ne : I.Nonempty) (dp : 1 ≤ V) (an : 0 ≤ A) {d : Vec n}
    (up : ∀ i, 0 < d i) (ax : ∀ i,4*‖amp Y I s θ v i‖ ≤ d i)
    (vy : ∀ z : Fin (markList Y j).length → ℂ, (∀ l, ‖z l‖ ≤ 1) →
      ∀ i,17*‖(∑ l,z l • (markList Y j).get l) i‖ ≤ d i^2)
    (h3 : (∑ i,d i^3)^4 ≤ V^I.card*(colSum Y W I + MarkLF.labelFee Y j))
    (h6 : (∑ i,d i^6) ≤ V^I.card*(colSum Y W I + MarkLF.labelFee Y j))
    (hu : (∑ i,d i^3) ≤ V^I.card)
    (ex : exp (∑ i,amp Y I s θ v i^2/2).re ≤ exp Z)
    (ev : ‖∫ w,evenNoise Y (signDir s θ) (signDir s (extendI I v)) j w ∂sample ν n‖ ≤ exp Z * A^I.card) :
    ‖(∫ w,evenNoise Y (signDir s θ) (signDir s (extendI I v)) j w ∂sample ν n) -
      mixedAt Y j (fittedCumulant (Wild45.raw ν 4) (amp Y I s θ v))‖ ≤
      exp Z * markedPrice V A ^ I.card * (colSum Y W I + MarkLF.labelFee Y j) := by
  have ep : 0 < colSum Y W I + MarkLF.labelFee Y j := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (HD44.budget_pos le_rfl _ _)
      (sum_nonneg fun i _ => cc_nn _ _)) (MarkLF.fee_nn ..)
  rw [←gen_marks hv] at ev ⊢
  exact marked_polar (markList Y j) hv dp ne.card_pos ep an up ax vy h3 h6 hu ex ev

end HD44.Six.Counts.SparseRank.Tiles
