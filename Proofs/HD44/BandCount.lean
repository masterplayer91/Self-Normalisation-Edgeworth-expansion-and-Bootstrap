import HD44.Spectral
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace GaussianPair
variable {x : Rows n p} {j k' : Fin p}

open Mill
section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Fin p → Set Ω} {S : Set Ω}
def bit (E : Set Ω) := E.indicator (fun _ => (1:ℝ))

theorem bd_bit {A : Set Ω} (h : MeasurableSet A) : BD (bit A) :=
  ⟨measurable_const.indicator h,1,zero_le_one,fun x => by
    by_cases e : x ∈ A <;> simp [bit,e]⟩

theorem bit_mean {A : Set Ω} (μ : Measure Ω) (h : MeasurableSet A) :
    (∫ x,bit A x ∂μ) = μ.real A := by
  rw [bit,integral_indicator h,setIntegral_const,smul_eq_mul,mul_one]

theorem empty_bound (m : ∀ j,MeasurableSet (E j)) (ms : MeasurableSet S)
    (empty : ∀ x ∈ S, ∀ j,x ∉ E j)
    (first : ∀ j, μ.real (E j) = a)
    (second : (∑ j,∑ k,μ.real (E j ∩ E k)) ≤ (1+b)*((p:ℝ)*a)^2) (ap : 0 < (p:ℝ)*a) :
    μ.real S ≤ b := by
  let N := fun x => ∑ j,bit (E j) x
  have h : BD N := BD.sum _ (fun j => bd_bit (m j))
  have t : (∫ x,N x ∂μ) = (p:ℝ)*a := by
    unfold N
    rw [integral_finset_sum _ fun j _ => (bd_bit (m j)).int μ]
    simp only [fun j => bit_mean μ (m j),first,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have u : (∫ x,N x^2 ∂μ) ≤ (1+b)*((p:ℝ)*a)^2 := by
    have e (x) : N x ^2 = ∑ j,∑ k, bit (E j ∩ E k) x := by
      rw [sq];unfold N; rw [sum_mul];apply sum_congr rfl;intro j _
      rw [mul_sum];apply sum_congr rfl;intro k _
      by_cases hj : x ∈ E j <;> by_cases hk : x ∈ E k <;> simp [bit,hj,hk]
    have mi (j k) := bd_bit ((m j).inter (m k))
    simp_rw [e]
    rw [integral_finset_sum _ (fun j _ => (BD.sum _ (mi j)).int μ)]
    simp_rw [fun j => integral_finset_sum univ (fun k _ => (mi j k).int μ),
      fun j k => bit_mean μ ((m j).inter (m k))]
    exact second
  let c := (p:ℝ)*a
  have v : ∀ x, bit S x*c^2 ≤ (N x^2-(2*c)*N x)+c^2 := by
    intro x
    by_cases hx : x ∈ S
    · have z : N x = 0 := sum_eq_zero fun j _ =>
        Set.indicator_of_not_mem (empty x hx j) _
      simp [z,bit,hx]
    simp only [bit,Set.indicator_of_not_mem hx,zero_mul]
    linarith only [sq_nonneg (N x-c)]
  have i := h.sq.int μ
  have j := (h.int μ).const_mul (2*c)
  have ij : Integrable (fun x => N x ^2 - (2*c)*N x) μ := i.sub j
  have q := integral_mono (((bd_bit ms).int μ).mul_const (c^2))
    ((i.sub j).add (integrable_const (c^2))) v
  simp only [Pi.add_apply,Pi.sub_apply,integral_mul_const,bit_mean μ ms,
    integral_add ij (integrable_const _),integral_sub i j,
    integral_const_mul,t,integral_const,measureReal_univ_eq_one,one_smul] at q
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ap)
  unfold c at q
  linarith only [u,q]

end
end GaussianPair
end HD44.Six
