import HD44.LaplaceExchange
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

open Counts.SparseRank (blurWidth blockExponent)
variable {σ : ℝ}

open GaussianPair (dens0 density N)
open Counts.SparseRank (kernelBlock tailKernel tailKernel_eq)

variable {d₀ : ℝ} {b t : Vec p}

variable {x : Vec p}
theorem far_weighted (hv : ν = W₁ ∨ ν = W₂) (reg : Regular P M Y)
    (law : spectralBounds P κ U) (cn : 0 < C) (ln : 0 ≤ L) (un : 0 ≤ U)
    (size : (I.card:ℝ) ≤ Dsize n p) (ss : ∀ j, |s j| = 1) (ht : On θ I)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (l : Labels ι p) (ca : ∀ j, ∑ i, |a j i| ≤ C)
    (loc : Location n p q T) (ku : 1 ≤ (I.card:ℝ)) (jp : 1 ≤ J)
    (sp : 0 < scaleB n p I.card J q) (su : scaleB n p I.card J q ≤ 1)
    (tx : 0 ≤ ∑ j,θ j*x j)
    (pay : 4*(L+mgfCost U L C+G+(2*√Real.pi+2)) ≤ J)
    (cut : J*T ≤ Dsize n p) (c₀ : ℝ)
    (w : (I → ℝ) → ℂ) (wm : Measurable w) (wb : ∀ v, ‖w v‖ ≤ 1) :
    let f := fun v => w v * inversion Y l a s θ x ν I (scaleB n p I.card J q) v
    let E := outside n I c₀ \ band n I c₀ (J*T)
    IntegrableOn f E ∧ ‖∫ v in E, f v‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  refine gau_integral sp (blur_lower loc ku jp cut) ((outside_meas ..).diff (band_meas ..))
    (wm.mul ((pre_meas ..).mul (transform_meas ..))) ?_
  intro v vh
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (wb v)).trans ?_
  exact far_norm vh loc ku jp sp su tx tp pay
    (transform_envelope hv reg law cn ln un size ss ht tp l ca v)

theorem weighted_inversion (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (ln : 0 ≤ L) (un : 0 ≤ U) (gn : 0 ≤ G) (tu : 1 ≤ T) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ U → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ (I : Finset (Fin p)), I.Nonempty → I.card ≤ order n p →
    ∀ q, Location n p q T →
    ∀ (ι : Type) [Fintype ι] (l : Labels ι p),
    let σ := scaleB n p I.card J q
    let h := heightB n p I.card J
    let b := blockExponent n p I.card T κ
    0 < σ ∧ σ ≤ 1 ∧ 0 < h ∧ σ*h = blurWidth n p I.card q ∧
      b + log (8*I.card) ≤ h^2/2 ∧ MeasurableSet (chart Y l 51) ∧
      (sample ν n).real (chart Y l 51)ᶜ ≤ exp (-b)/4 ∧
    ∀ (s θ x : Vec p), (∀ j, |s j| = 1) → On θ I →
      ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → 0 ≤ ∑ j,θ j*x j →
    ∀ a : Fin p → ι → ℝ, (∀ j, ∑ i, |a j i| ≤ C) →
    ∀ w : (I → ℝ) → ℂ, Measurable w → (∀ v, ‖w v‖ ≤ 1) →
    IntegrableOn (fun v => w v * inversion Y l a s θ x ν I σ v) (outside n I c₀) ∧
    ‖∫ v in outside n I c₀,w v * inversion Y l a s θ x ν I σ v‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) := by
  let J := max (2*(|Counts.massCost T κ+5|+9)) (4*(L+mgfCost U L C+(G+1)+(2*√Real.pi+2)))
  have ja : 2*(|Counts.massCost T κ+5|+9) ≤ J := le_max_left ..
  have jb : 4*(L+mgfCost U L C+(G+1)+(2*√Real.pi+2)) ≤ J := le_max_right ..
  have jp : 1 ≤ J := by linarith [abs_nonneg (Counts.massCost T κ+5)]
  obtain ⟨τ₁,p₁,h₁⟩ := fitted_band_integral mn kp cn cp ln un (show 0 ≤ G+1 by positivity)
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le jp tu)) ln
  obtain ⟨τ₂,p₂,h₂⟩ := width_cutoff T
  obtain ⟨τ₃,p₃,h₃⟩ := one_cutoff mn kp
    (show 0 ≤ chartPrice T κ by unfold chartPrice;positivity) cp 1 (J*T)
  refine ⟨J,jp,min (min τ₁ τ₂) (min τ₃ (Mill.limit 1 M U)),
    lt_min (lt_min p₁ p₂) (lt_min p₃ (Mill.limit_pos _ _ _ mn)),?_⟩
  intro n p hn hp rate P Y std law des ν hv I ine io q loc ι inst l
  obtain ⟨⟨r₁,r₂⟩,r₃,r₄⟩ := (by simpa only [lt_min_iff] using rate :
    (goalRate n p < τ₁ ∧ goalRate n p < τ₂) ∧
    goalRate n p < τ₃ ∧ goalRate n p < Mill.limit 1 M U)
  have reg := reg_of_limit mn zero_lt_one std r₄ des
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  obtain ⟨_,size,_,cut,_,_,sc⟩ := h₃ n p r₃ I.card ku io
  obtain ⟨sp,su,hp',w,tail⟩ := smoothing loc ku ja (h₂ n p r₂ q loc I.card io)
  refine ⟨sp,su,hp',w,tail,chart_meas ..,rare_chart (I:=I) hv reg ku l sc,?_⟩
  intro s θ x ss ht tp tx a ca wv wm wb
  obtain ⟨fi,fb⟩ := far_weighted hv reg law cn ln un size ss ht tp l ca loc ku jp sp su tx jb cut c₀ wv wm wb
  have fee (v : I → ℝ) (_ : v ∈ band n I c₀ (J*T)) :
      ‖wv v * prefactor I θ x (scaleB n p I.card J q) v‖ ≤ exp (L*((I.card:ℝ)*Dsize n p)) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (wb v)).trans ?_
    exact (pre_norm sp su tx tp v).trans (exp_le_exp.mpr (sub_le_self _ (by positivity)))
  obtain ⟨hi,hb⟩ := h₁ n p r₁ P Y std law des ν hv I ine io s θ ss ht tp ι l a ca
    _ (wm.mul (pre_meas ..)) fee
  simp only [mul_assoc] at hi hb
  exact combine_regions ku hi hb fi fb


end Cubic
end Uniform
end HD44.Six
