import HD44.InversionFactor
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

def chartPrice (T κ : ℝ) := |Counts.massCost T κ+5|+8

theorem rare_chart (hv : ν = W₁ ∨ ν = W₂) (reg : Regular P M Y)
    (ku : 1 ≤ (I.card:ℝ)) (l : Labels ι p)
    (sc : mu n p*(coreBound n p M + chartPrice T κ*((I.card:ℝ)*Dsize n p)) ≤ 1) :
    (sample ν n).real (chart Y l 51)ᶜ ≤ exp (-(blockExponent n p I.card T κ))/4 := by
  obtain ⟨hw⟩ : Nonempty (Weight ν) := by
    rcases hv with rfl|rfl
    · exact ⟨Wild45.weight1⟩
    · exact ⟨Wild45.weight2⟩
  have dx := size_lb (n:=n) (p:=p)
  have hd := le_mul_of_one_le_left (zero_le_one.trans dx) ku
  have kd := dx.trans hd
  refine (chart_exception hw hv reg l sc).trans ?_
  refine (mul_le_mul_of_nonneg_right (two_p_sq hd) (exp_pos _).le).trans ?_
  rw [←exp_add,←exp_log (by norm_num : (0:ℝ) < 4),←exp_sub,exp_le_exp,exp_log (by norm_num : (0:ℝ) < 4)]
  unfold blockExponent chartPrice
  linarith only [kd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_le_mul_of_nonneg_right (le_abs_self (Counts.massCost T κ+5)) (zero_le_one.trans kd)]

def inversion (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ x : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ : ℝ) (v : I → ℝ) :=
  prefactor I θ x σ v * blockTransform Y l a s θ ν I v

variable {x : Vec p}
theorem far_integral (hv : ν = W₁ ∨ ν = W₂) (reg : Regular P M Y)
    (law : spectralBounds P κ U) (cn : 0 < C) (ln : 0 ≤ L) (un : 0 ≤ U)
    (size : (I.card:ℝ) ≤ Dsize n p) (ss : ∀ j, |s j| = 1) (ht : On θ I)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (l : Labels ι p) (ca : ∀ j, ∑ i, |a j i| ≤ C)
    (loc : Location n p q T) (ku : 1 ≤ (I.card:ℝ)) (jp : 1 ≤ J)
    (sp : 0 < scaleB n p I.card J q) (su : scaleB n p I.card J q ≤ 1)
    (tx : 0 ≤ ∑ j,θ j*x j)
    (pay : 4*(L+mgfCost U L C+G+(2*√Real.pi+2)) ≤ J)
    (cut : J*T ≤ Dsize n p) (c₀ : ℝ) :
    let f := inversion Y l a s θ x ν I (scaleB n p I.card J q)
    let E := outside n I c₀ \ band n I c₀ (J*T)
    IntegrableOn f E ∧ ‖∫ v in E, f v‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  refine gau_integral sp (blur_lower loc ku jp cut) ((outside_meas ..).diff (band_meas ..))
    ((pre_meas ..).mul (transform_meas ..)) ?_
  intro v vh
  exact far_norm vh loc ku jp sp su tx tp pay
    (transform_envelope hv reg law cn ln un size ss ht tp l ca v)

theorem combine_regions {f : (I → ℝ) → ℂ}
    (ku : 1 ≤ (I.card:ℝ)) (hi : IntegrableOn f (band n I c₀ H₁))
    (hb : ‖∫ v in band n I c₀ H₁, f v‖ ≤ exp (-(G+1)*((I.card:ℝ)*Dsize n p)))
    (fi : IntegrableOn f (outside n I c₀ \ band n I c₀ H₁))
    (fb : ‖∫ v in outside n I c₀ \ band n I c₀ H₁, f v‖ ≤ exp (-(G+1)*((I.card:ℝ)*Dsize n p))) :
    IntegrableOn f (outside n I c₀) ∧
    ‖∫ v in outside n I c₀, f v‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  have sub : band n I c₀ H₁ ⊆ outside n I c₀ := fun _ h => h.1
  have eq := Set.union_diff_cancel sub
  have kd := one_le_mul_of_one_le_of_one_le ku (size_lb (n:=n) (p:=p))
  refine ⟨eq ▸ hi.union fi,?_⟩
  have z := setIntegral_union (Set.disjoint_sdiff_right)
    ((outside_meas n I c₀).diff (band_meas n I c₀ H₁)) hi fi
  rw [eq] at z
  rw [z]
  refine (norm_add_le ..).trans ((add_le_add hb fb).trans ?_)
  rw [←two_mul]
  have a : 2 ≤ exp ((I.card:ℝ)*Dsize n p) := by linarith [add_one_le_exp ((I.card:ℝ)*Dsize n p)]
  exact (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)

end Cubic
end Uniform
end HD44.Six
