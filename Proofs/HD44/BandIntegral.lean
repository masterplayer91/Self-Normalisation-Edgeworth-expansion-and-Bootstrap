import HD44.BlockTransform
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

open Counts.SparseRank (fitLinear)
variable {G c₀ H₁ U : ℝ} {θ s : Vec p} {l : Labels ι p} {a : Fin p → ι → ℝ}

theorem pay_volume {f : (I → ℝ) → ℂ}
    (ine : I.Nonempty) (cp : 0 < c₀) (hn : 0 ≤ H₁)
    (mf : Measurable f)
    (h : ∀ v ∈ band n I c₀ H₁, ‖f v‖ ≤ exp (-(G+(2*H₁+2))*((I.card:ℝ)*Dsize n p))) :
    IntegrableOn f (band n I c₀ H₁) ∧
    ‖∫ v in band n I c₀ H₁,f v‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨fin,price⟩ := band_volume (n:=n) ine cp hn
  constructor
  · have i : IntegrableOn (fun _ => exp (-(G+(2*H₁+2))*((I.card:ℝ)*Dsize n p)))
        (band n I c₀ H₁) := integrableOn_const.mpr (.inr fin)
    exact Integrable.mono' i mf.aestronglyMeasurable
      ((ae_restrict_iff' (band_meas n I c₀ H₁)).mpr (Eventually.of_forall h))
  · refine (norm_setIntegral_le_of_norm_le_const fin h).trans
      ((mul_le_mul_of_nonneg_left price (exp_pos _).le).trans_eq ?_)
    rw [←exp_add];congr 1;ring

/-- The band integral in the tilted inversion of signed fitted faces.
The outside factor can depend on the spatial point, tilt and Gaussian blur. -/
theorem fitted_band_integral (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (ln : 0 ≤ L) (un : 0 ≤ U) (gn : 0 ≤ G) (hn : 0 ≤ H₁) (an : 0 ≤ A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ U → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ (I : Finset (Fin p)), I.Nonempty → I.card ≤ order n p →
    ∀ (s θ : Vec p), (∀ j, |s j| = 1) → On θ I →
      ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
    ∀ (ι : Type) [Fintype ι] (l : Labels ι p) (a : Fin p → ι → ℝ),
      (∀ j, ∑ i, |a j i| ≤ C) →
    ∀ f : (I → ℝ) → ℂ, Measurable f →
      (∀ v ∈ band n I c₀ H₁, ‖f v‖ ≤ exp (A*((I.card:ℝ)*Dsize n p))) →
    IntegrableOn (fun v => f v * blockTransform Y l a s θ ν I v) (band n I c₀ H₁) ∧
    ‖∫ v in band n I c₀ H₁, f v * blockTransform Y l a s θ ν I v‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨τ,tp,h⟩ := uniform_faces mn kp cn cp ln un
    (show 0 ≤ A+G+(2*H₁+2) by positivity) H₁
  refine ⟨τ,tp,?_⟩
  intro n p hn' hp rate P Y std law des ν hv I ine io s θ ss ht til ι inst l a ca f mf fee
  refine pay_volume ine cp hn (mf.mul (transform_meas Y l a s θ ν I)) ?_
  intro v vb
  obtain ⟨d,hd,unit,eq⟩ := radial Y l a s θ ν I v (band_len ine cp vb).1
  have decay := h n p rate P Y std law des ν hv I ine io s θ d ss hd unit ht til
    (len I v) vb.1 vb.2 ι l a ca
  rw [norm_mul,eq]
  refine (mul_le_mul (fee v vb) decay (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [←exp_add];congr 1;ring

end Cubic
end Uniform
end HD44.Six
