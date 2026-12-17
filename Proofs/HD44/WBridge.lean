import HD44.WLocal
import HD44.WSmooth
import HD44.WShiftSize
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


def LocalVariation (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p))
    (F : Mat p) (κ R H D : ℝ) : Prop :=
  ∀ c₀ : ℝ, ∀ u : I → Bool, ∀ h : ℝ, 0 ≤ h → q*h ≤ 2 → ∀ z : Vec p,
    (∀ i ∈ I, |z i - boundAt (trim Y) q t i| ≤ h) →
    |(∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R,refWave Y q t ν I κ 0 c₀ H u x) -
      ∫ x in Uniform.Cubic.orthant I (boundAt (trim Y) q t) ∩ innerBall n I R,
        refWave Y q t ν I κ 0 c₀ H u x| ≤ D^I.card*(q*h)*joint (table F q) I

theorem shift_transfer
    (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (rs : goalRate n p < window η M K T κ) (ok : good P M 1 δ W Y)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (sn : 0 ≤ S) (hs : |sign| ≤ 1)
    (side : r' = 2*blurWidth n p I.card q ∨ r' = -(2*blurWidth n p I.card q))
    (rq : |r'| * q ≤ 1) (cp : 0 < c₀) (rate : goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹)
    (dn : 0 ≤ V) (mv : LocalVariation Y q t ν I F κ R H V) :
    |evenCoreMass Y q t ν I κ 0 R H (fun i => center Y W q t S M sign i+r') -
      evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t)| ≤
      BlockCost F q I (colSum Y W I) (2*(V*shiftSize S M)) := by
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨h,hn,hq,hb,hz⟩ := shift_size (Y:=Y) loc ne W sn hs side rq M t
  rw [←sum_core_mass mn kp law rg cl io hv ne cp rate,
    ←sum_core_mass mn kp law rg cl io hv ne cp rate,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ =>
    mv c₀ u h hn hq _ hz).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    BlockCost,mul_pow,mul_pow]
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (pow_nonneg dn _)) (joint_nn (table_nn _ _) _))
    (show (0:ℝ) ≤ 2^I.card by positivity)).trans_eq ?_
  ring

theorem smooth_blocks (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) (hn : 0 ≤ H)
    (η T R b ρ : ℝ) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ j₀ : ℝ, 1 ≤ j₀ → ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ (P : RowLaw p) (Y : Rows n p), Laws P M κ K b ρ → Mill.design P M Y →
      ∀ q t : ℝ, Location n p q T →
      (∀ j,∑ i, |coefficients n (chart Y q t) j i| ≤ trialR η M K T κ) →
      ∀ ν, ν = W₁ ∨ ν = W₂ →
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ c₀ : ℝ, SmallBlur Y q t ν I κ (scaleB n p I.card j₀ q) c₀ R H X := by
  have ln : 0 ≤ spatialScale κ R := by unfold spatialScale; positivity
  have bn : 0 ≤ trialR η M K T κ := zero_le_one.trans (le_max_left ..)
  obtain ⟨X,xn,τ₁,p₁,h⟩ := uniform_smoothing mn kp ku.le ln bn hn T
  refine ⟨X,xn,?_⟩
  intro j₀ jp
  obtain ⟨τ₂,p₂,w⟩ := trial_scale T jp
  refine ⟨min τ₁ τ₂,lt_min p₁ p₂,?_⟩
  intro n p _ _ rate rs P Y law des q t loc ca ν hv I ne io c₀ u x hx
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  have su := (w n p r₂ q loc I ne io).2.2.2.1
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small des mn (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨ht,th,up⟩ := canonicalTilt_spec mn kp law rg cl io (fun j _ => select_abs I u j) x
  exact h n p r₁ P Y law.std law.spec des ν hv I ne io _ _ ht
    (up.trans (ball_room κ hx)) (select_abs I u) q t ca loc j₀ jp su (extendI I x) th c₀

end HD44.Six.Counts.SparseRank.Tiles
