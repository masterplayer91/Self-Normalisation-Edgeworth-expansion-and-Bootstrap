import HD44.RDensityMatch
import HD44.WBall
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

open Uniform.Cubic (orthant)
variable {D₀ V z : ℝ}

theorem ball_room (κ : ℝ) (hv : v ∈ innerBall n I R) :
    (2/κ)^2 * ∑ j : I,v j^2 ≤ ((2/κ)^2 * R^2)*((I.card:ℝ)*Dsize n p) := by
  change len I v ≤ R*√(I.card:ℝ)*√(Dsize n p) at hv
  rw [←Uniform.Cubic.len_sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2).trans_eq ?_
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (zero_le_one.trans size_lb),mul_assoc]

theorem three_fees (ne : I.Nonempty) (G : ℝ) :
    3 * exp (-(G+2)*((I.card:ℝ)*Dsize n p)) ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  have k : (1:ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
  have l := one_le_mul_of_one_le_of_one_le k (size_lb (n:=n) (p:=p))
  have a : 3 ≤ exp 2 := by linarith [add_one_le_exp 2]
  apply (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith only [l]

def spatialError (n : ℕ) (I : Finset (Fin p)) (G B V : ℝ)
    (w : (I → Bool) → (I → ℝ) → ℝ) (u : I → Bool) (x : I → ℝ) :=
  exp (-G*((I.card:ℝ)*Dsize n p)) + B^I.card*V*w u x

theorem charge_all
    (ne : I.Nonempty) (bn : 0 ≤ B) (_dn : 0 ≤ D₀) (vn : 0 ≤ V)
    (y : Vec p) (f ref w : (I → Bool) → (I → ℝ) → ℝ)
    (tail : ∀ u, (∫ x in Uniform.Cubic.orthant I y \ innerBall n I R, |f u x|) ≤
      exp (-ballLoss 0 T κ*((I.card:ℝ)*Dsize n p)))
    (support : ∀ u, ∀ x ∉ innerBall n I R, ref u x = 0)
    (pos : ∀ u x,0 ≤ w u x)
    (price : ∀ u, Integrable (w u) ∧
      (∫ x in Uniform.Cubic.orthant I y,w u x) ≤ D₀^I.card * joint (table F q) I) :
    (∀ u, IntegrableOn (spatialError n I (ballLoss R T κ) B V w u)
      (Uniform.Cubic.orthant I y ∩ innerBall n I R)) ∧
    (∑ u,charge (Uniform.Cubic.orthant I y) (innerBall n I R) (f u) (ref u)
      (spatialError n I (ballLoss R T κ) B V w u)) ≤
      (2*(B*D₀))^I.card * V * joint (table F q) I + exp (-blockExponent n p I.card T κ)/4 := by
  let c := exp (-ballLoss R T κ*((I.card:ℝ)*Dsize n p))
  let b := exp (-ballLoss 0 T κ*((I.card:ℝ)*Dsize n p))
  let O := Uniform.Cubic.orthant I y
  let U := innerBall n I R
  let C := B^I.card*V
  have cn : 0 ≤ C := by unfold C; positivity
  have ci : IntegrableOn (fun _ : I → ℝ => c) (O ∩ U) :=
    ((integrableOn_const (C:=c)).mpr (.inr (innerBall_volume n I R).1)).mono_set Set.inter_subset_right
  have wi (u) : IntegrableOn (fun x => C*w u x) (O ∩ U) :=
    ((price u).1.const_mul C).integrableOn
  refine ⟨fun u => ci.add (wi u),?_⟩
  have bound (u) : charge O U (f u) (ref u) (spatialError n I (ballLoss R T κ) B V w u)
      ≤ (∫ _x in O ∩ U,c) + C*(D₀^I.card * joint (table F q) I) + b := by
    have ze : (∫ x in O \ U, |ref u x|) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      rw [support u x hx.2,abs_zero]
    rw [charge,ze,add_zero]
    apply add_le_add _ (tail u)
    change (∫ x in O ∩ U,c+C*w u x) ≤ _
    rw [integral_add ci (wi u),integral_const_mul]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ cn
    exact (setIntegral_mono_set (price u).1.integrableOn
      (Eventually.of_forall (pos u)) (Eventually.of_forall fun _ h => h.1)).trans
        (price u).2
  refine (sum_le_sum fun u _ => bound u).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  have ge := ball_loss (n:=n) ne (le_refl (ballLoss R T κ)) y
  have se := signs_loss (n:=n) ne (le_refl (ballLoss 0 T κ))
  have e : (∑ _u : I → Bool,C*(D₀^I.card * joint (table F q) I)) =
      (2*(B*D₀))^I.card * V * joint (table F q) I := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    unfold C
    push_cast
    rw [mul_pow,mul_pow]
    ring
  rw [e]
  change (∑ _u : I → Bool, ∫ _x in O ∩ U,c) ≤ _ at ge
  change (∑ _u : I → Bool,b) ≤ _ at se
  linarith only [ge,se]

end HD44.Six.Counts.SparseRank.Tiles
