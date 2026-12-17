import HD44.WXBound
import HD44.WXPolarPrice
import HD44.WXCauchy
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


def markedPrice (D A : ℝ) := max (polarPrice D) ((A+cumulantPrice D)*polarThreshold D)
theorem markedPrice_pos (dp : 1 ≤ V) (A : ℝ) : 0 < markedPrice V A :=
  zero_lt_one.trans_le ((polarPrice_one dp).trans (le_max_left ..))

theorem word_zero (L : List (Fin n → ℂ)) :
    L.foldr symbolD (fun _ => (0:ℂ)) = (fun _ => (0:ℂ)) := by
  induction L with
  | nil => rfl
  | cons v vs ih => rw [List.foldr_cons,ih]; funext z; simp [symbolD]

theorem marked_polar {a : Fin n → ℂ} {d : Vec n} (L : List (Fin n → ℂ))
    (hv : ν = W₁ ∨ ν = W₂) (dp : 1 ≤ V) (kp : 1 ≤ k) (ep : 0 < X)
    (an : 0 ≤ A) (up : ∀ i,0 < d i) (ax : ∀ i,4*‖a i‖ ≤ d i)
    (vy : ∀ z : Fin L.length → ℂ, (∀ i,‖z i‖ ≤ 1) → ∀ i,17*‖(∑ r,z r • L.get r) i‖ ≤ d i^2)
    (h3 : (∑ i,d i^3)^4 ≤ V^k*X) (h6 : (∑ i,d i^6) ≤ V^k*X) (hu : ∑ i,d i^3 ≤ V^k)
    (ex : exp (∑ i,a i^2/2).re ≤ exp Z)
    (ev : ‖L.foldr symbolD (generating ν a) 0‖ ≤ exp Z * A^k) :
    ‖L.foldr symbolD (generating ν a) 0 -
      L.foldr symbolD (fittedCumulant (Wild45.raw ν 4) a) 0‖ ≤
      exp Z * markedPrice V A ^ k * X := by
  have pn := zero_le_one.trans (polarPrice_one dp)
  have cn := zero_le_one.trans (cumulantPrice_one dp)
  have tn := zero_le_one.trans (polarThreshold_one dp)
  rcases lt_or_ge (polarThreshold V ^ k * X) 1 with small|large
  · apply symbol_cauchy L (slot_word_differentiable hv a)
      (fittedCumulant_word_differentiable _ a)
    intro z hz
    refine (polar_small hv dp kp ep up ax (vy z hz) h3 h6 small).trans ?_
    apply mul_le_mul_of_nonneg_right _ ep.le
    exact mul_le_mul ex (pow_le_pow_left₀ pn (le_max_left ..) k) (by positivity) (exp_pos _).le
  have bd : ‖L.foldr symbolD (fittedCumulant (Wild45.raw ν 4) a) 0‖ ≤
      exp Z * cumulantPrice V ^ k := by
    have zd (L : List (Fin n → ℂ)) :
        Differentiable ℂ (L.foldr symbolD (fun _ => (0:ℂ))) := by
      rw [word_zero]
      exact differentiable_const _
    have h := symbol_cauchy L (fittedCumulant_word_differentiable (Wild45.raw ν 4) a)
      zd (B:=exp Z * cumulantPrice V ^ k) (fun z hz => by
        rw [sub_zero]
        exact (cumulant_bound hv dp kp up ax (vy z hz) hu).trans
          (mul_le_mul_of_nonneg_right ex (pow_nonneg cn _)))
    rwa [word_zero,sub_zero] at h
  refine (norm_sub_le ..).trans ((add_le_add ev bd).trans ?_)
  rw [←mul_add]
  have h : A^k+cumulantPrice V^k ≤ markedPrice V A ^ k * X := by
    refine (pow_add_pow_le an cn (Nat.ne_of_gt kp)).trans ?_
    refine (le_mul_of_one_le_right (pow_nonneg (add_nonneg an cn) k) large).trans ?_
    rw [←mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (add_nonneg an cn) tn) (le_max_right ..) k) ep.le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

end HD44.Six.Counts.SparseRank.Tiles
