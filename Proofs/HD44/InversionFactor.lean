import HD44.GaussianVolume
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

/-- exp(-z·x+σ² z·z/2), where z=θ+i v and z·z is bilinear. -/
def prefactor (I : Finset (Fin p)) (θ x : Vec p) (σ : ℝ) (v : I → ℝ) :=
  Complex.exp (pair
    (-(∑ j, θ j*x j) + σ^2/2*((∑ j, θ j^2)-len I v^2))
    (-(∑ j, extendI I v j*x j) + σ^2*(∑ j, θ j*extendI I v j)))

variable {x : Vec p}

theorem pre_meas (I : Finset (Fin p)) (θ x : Vec p) (σ : ℝ) :
    Measurable (prefactor I θ x σ) := by
  have m : Measurable (len I) := (Finset.measurable_sum _
    (fun j _ => (extend_meas I j).pow_const 2)).sqrt
  have e (j : Fin p) := extend_meas I j
  unfold prefactor pair
  fun_prop

theorem pre_norm (sp : 0 < σ) (su : σ ≤ 1)
    (tx : 0 ≤ ∑ j,θ j*x j) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (v : I → ℝ) :
    ‖prefactor I θ x σ v‖ ≤ exp (L*((I.card:ℝ)*Dsize n p) - σ^2*len I v^2/2) := by
  rw [prefactor,Complex.norm_exp,pair]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  apply exp_le_exp.mpr
  have z : 0 ≤ ∑ j,θ j^2 := by positivity
  linarith only [tx,tp,z,mul_le_mul_of_nonneg_right (show σ^2 ≤ 1 by nlinarith) z]

def outside (n : ℕ) (I : Finset (Fin p)) (c₀ : ℝ) :=
  {v : I → ℝ | c₀*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ len I v}
theorem outside_meas (n : ℕ) (I : Finset (Fin p)) (c₀ : ℝ) :
    MeasurableSet (outside n I c₀) := by
  have m : Measurable (len I) := (Finset.measurable_sum _
    (fun j _ => (extend_meas I j).pow_const 2)).sqrt
  exact measurableSet_le measurable_const m

theorem far_norm {v : I → ℝ} {B : ℝ}
    (vh : v ∈ outside n I c₀ \ band n I c₀ (J*T))
    (loc : Location n p q T) (ku : 1 ≤ (I.card:ℝ)) (jp : 1 ≤ J)
    (sp : 0 < scaleB n p I.card J q) (su : scaleB n p I.card J q ≤ 1)
    (tx : 0 ≤ ∑ j,θ j*x j) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (pay : 4*(L+B+G+(2*√Real.pi+2)) ≤ J)
    {z : ℂ} (env : ‖z‖ ≤ exp (B*((I.card:ℝ)*Dsize n p))) :
    ‖prefactor I θ x (scaleB n p I.card J q) v * z‖ ≤
      exp (-(G+(2*√Real.pi+2))*((I.card:ℝ)*Dsize n p)) * gau (scaleB n p I.card J q) I v := by
  have big : J*T*(n:ℝ)^2 ≤ len I v*(√(I.card:ℝ))^198*(√(Dsize n p))^9 :=
    le_of_not_ge fun g => vh.2 ⟨vh.1,g⟩
  have sz := beyond loc ku jp big
  rw [norm_mul]
  refine (mul_le_mul (pre_norm sp su tx tp v) env (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [gau,←exp_add,←exp_add,exp_le_exp]
  have kd := one_le_mul_of_one_le_of_one_le ku (size_lb (n:=n) (p:=p))
  linarith only [sz,mul_le_mul_of_nonneg_right pay (zero_le_one.trans kd)]

end Cubic
end Uniform
end HD44.Six
