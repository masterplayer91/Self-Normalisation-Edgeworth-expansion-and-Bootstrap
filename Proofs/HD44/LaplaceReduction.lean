import HD44.LaplaceDecay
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

def signedLow (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (s θ t : Vec p) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p)) (σ c₀ : ℝ) :=
  (∫ v in (outside n I c₀)ᶜ,signedTransform Y l a s θ t ν I σ v).re / (2*Real.pi)^I.card

theorem split_normalized {E : Type} [MeasureSpace E]
    {f : E → ℂ} {D : Set E} (me : MeasurableSet D) (hi : Integrable f)
    (den : 1 ≤ A) (val : (∫ v,f v) = ((A*q : ℝ):ℂ))
    (out : ‖∫ v in D, f v‖ ≤ R) :
    |q - (∫ v in Dᶜ,f v).re/A| ≤ R := by
  have ap := zero_lt_one.trans_le den
  have h := congrArg Complex.re ((integral_add_compl (f:=f) me hi).trans val)
  rw [Complex.add_re,Complex.ofReal_re] at h
  rw [show q - (∫ v in Dᶜ,f v).re/A = (∫ v in D,f v).re/A by
    field_simp; linarith,abs_div,abs_of_pos ap]
  exact (div_le_self (abs_nonneg _) den).trans ((Complex.abs_re_le_norm _).trans out)

theorem signed_remainder (hv : ν = W₁ ∨ ν = W₂) (ht : On θ I)
    (hp : ∀ j ∈ I, 1 ≤ θ j) (sp : 0 < σ)
    (err : ‖∫ v in outside n I c₀, signedTransform Y l a s θ t ν I σ v‖ ≤ R) :
    |(∫ x in orthant I t,smoothDensity Y l a s (extendI I x) ν I σ) -
      signedLow Y l a s θ t ν I σ c₀| ≤ R := by
  obtain ⟨i,e⟩ := signed_exchange hv ht hp sp Y l a s t
  exact split_normalized (outside_meas ..) i (one_le_pow₀ (by linarith [Real.two_le_pi])) e err

def absoluteLow (Y : Rows n p) (l : Labels ι p) (a : Fin p → ι → ℝ)
    (θ : (I → Bool) → Vec p) (t : Vec p) (ν : ProbabilityMeasure ℝ) (σ c₀ : ℝ) :=
  ∑ u : I → Bool,signedLow Y l a (selectSigns I u) (θ u) t ν I σ c₀

theorem signs_pay (I : Finset (Fin p)) (n : ℕ) [NeZero n] (G : ℝ) :
    (Fintype.card (I → Bool):ℝ) * exp (-(G+1)*((I.card:ℝ)*Dsize n p))
      ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  have c : (2:ℝ) ≤ exp (Dsize n p) := by linarith [size_lb (n:=n) (p:=p), add_one_le_exp (Dsize n p)]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) c _) (exp_pos _).le).trans_eq ?_
  rw [←exp_nat_mul,←exp_add];congr 1;ring

theorem absolute_remainder (f : (I → Bool) → ℝ) {θ : (I → Bool) → Vec p}
    (h : ∀ u, |f u - signedLow Y l a (selectSigns I u) (θ u) t ν I σ c₀| ≤
      exp (-(G+1)*((I.card:ℝ)*Dsize n p))) :
    |(∑ u,f u) - absoluteLow Y l a θ t ν σ c₀| ≤ exp (-G*((I.card:ℝ)*Dsize n p)) := by
  rw [absoluteLow,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun u _ => h u)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact signs_pay I n G

end Cubic
end Uniform
end HD44.Six
