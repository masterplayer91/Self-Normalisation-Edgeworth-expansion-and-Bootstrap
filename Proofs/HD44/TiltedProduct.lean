import HD44.TiltedNormal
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

def inside (I : Finset (Fin p)) (θ z : Vec p) (v : I → ℝ) :=
  Complex.exp (pair (∑ j,θ j*z j) (∑ j,extendI I v j*z j))

theorem sum_on (h : On d I) : (∑ j,d j) = ∑ j : I,d j := by
  rw [←Finset.sum_subtype I (fun j => Iff.rfl)]
  symm
  exact sum_subset (subset_univ _) (fun j _ => h j)

theorem pair_sum (a b : I → ℝ) :
    pair (∑ j,a j) (∑ j,b j) = ∑ j,pair (a j) (b j) := by
  simp only [pair,Complex.ofReal_sum,sum_mul,sum_add_distrib]

theorem product_wave (ht : On θ I) (x z : Vec p) (σ : ℝ) (v : I → ℝ) :
    prefactor I θ x σ v * inside I θ z v =
      ∏ j : I,oneWave σ (θ j) (z j - x j) (v j) := by
  have a (w : Vec p) : ∑ j,θ j*w j = ∑ j : I,θ j*w j :=
    sum_on (I:=I) (d:=fun j => θ j*w j) fun j h => by simp [ht j h]
  have b (w : Vec p) : ∑ j,extendI I v j*w j = ∑ j : I,v j*w j := by
    rw [sum_on (d:=fun j => extendI I v j*w j) (I:=I) (by
      intro j h; simp [extendI,h])]
    apply sum_congr rfl
    intro i _
    simp [extendI,i.property]
  have c : ∑ j,θ j^2 = ∑ j : I, θ j^2 :=
    sum_on (I:=I) (d:=fun j => θ j^2) fun j h => by simp [ht j h]
  have e : ∑ j,θ j*extendI I v j = ∑ j : I, θ j*v j := by
    rw [a]
    apply sum_congr rfl
    intro i _
    simp [extendI,i.property]
  unfold prefactor inside oneWave
  rw [e,c,a x,a z,b x,b z,len_sq,←Complex.exp_add,←Complex.exp_sum,←pair_sum]
  have sub (r s t u : ℝ) : pair r s + pair t u = pair (r+t) (s+u) := by
    unfold pair;push_cast;ring
  rw [sub]
  congr 2 <;> simp only [←Finset.sum_neg_distrib,←sum_sub_distrib,mul_sum,
    ←sum_add_distrib] <;> apply sum_congr rfl <;> intro j _ <;> ring

theorem product_inverse (ht : On θ I) (x z : Vec p) (sp : 0 < σ) :
    (∫ v,prefactor I θ x σ v * inside I θ z v) =
    (((2*Real.pi)^I.card * ∏ j : I,normalDensity σ (z j-x j) : ℝ) : ℂ) := by
  simp_rw [product_wave ht]
  rw [integral_fintype_prod_eq_prod (f:=fun j : I => oneWave σ (θ j) (z j-x j))]
  simp_rw [one_wave_integral sp]
  rw [←Complex.ofReal_prod,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe]

end Cubic
end Uniform
end HD44.Six
