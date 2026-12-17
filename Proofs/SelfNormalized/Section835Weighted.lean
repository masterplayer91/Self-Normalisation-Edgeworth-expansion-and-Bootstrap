import SelfNormalized.Section835Design
import SelfNormalized.Section835Independent
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {ν : ProbabilityMeasure ℝ}
def gramPrice (n : ℕ) (B H : ℝ) :=
  2*exp (-(n:ℝ)*(1/16)^2/(4*((B^2+1)*H^2)^2))

def boundedWeights (ν : ProbabilityMeasure ℝ) (B : ℝ) :=
  (∫ w,w ∂(ν:Measure ℝ)) = 0 ∧ (∫ w,w^2 ∂(ν:Measure ℝ)) = 1 ∧
  ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B

theorem weighted_core (ν : ProbabilityMeasure ℝ) (ho : 1 ≤ H)
    (g : ℝ → ℝ) (gm : Measurable g)
    (gb : ∀ᵐ w ∂(ν:Measure ℝ), |g w| ≤ B^2+1)
    (gz : (∫ w,g w ∂(ν:Measure ℝ)) = 0)
    (v h : Fin n → ℝ) (cap : ∀ i ∈ core v H, |h i| ≤ H^2) :
    (sample ν n).real {w | (n:ℝ)/16 ≤ |∑ i ∈ core v H, g (w i)*h i|} ≤
      gramPrice n B H := by
  let I := core v H
  let f : Fin n → ℝ → ℝ := fun i z => if i ∈ I then g z * h i else 0
  have hp : 0 < H := by linarith
  have fm (i) : Measurable (f i) := by
    by_cases j : i ∈ I
    · simp only [f,if_pos j]; exact gm.mul_const _
    · simp only [f,if_neg j]; exact measurable_const
  have fb (i) : ∀ᵐ z ∂(ν:Measure ℝ), |f i z| ≤ (B^2+1)*H^2 := by
    filter_upwards [gb] with z hz
    by_cases j : i ∈ I
    · rw [show f i z = g z*h i by simp [f,j],abs_mul]
      exact mul_le_mul hz (cap i j) (abs_nonneg _) (by positivity)
    · simp only [f,if_neg j,abs_zero];positivity
  have fz (i) : (∫ z, f i z ∂(ν:Measure ℝ)) = 0 := by
    by_cases j : i ∈ I
    · simp only [f,if_pos j,integral_mul_const,gz,zero_mul]
    · simp [f,j]
  have db : (1:ℝ)/16 ≤ 2*((B^2+1)*H^2) := by
    have hh := pow_le_pow_left₀ (by norm_num) ho 2
    nlinarith only [hh,mul_nonneg (sq_nonneg B) (sq_nonneg H)]
  have a := independent_tail ν f fm fb fz (by positivity) (by norm_num) db
  have eq (w : Fin n → ℝ) : ∑ i,f i (w i) = ∑ i ∈ core v H,g (w i)*h i := by
    simp only [f,←sum_filter,filter_mem_eq_inter,univ_inter,I]
  simp only [eq,show (n:ℝ)*(1/16)=(n:ℝ)/16 by ring] at a
  exact a

theorem weighted_tails (m : boundedWeights ν B) (ho : 1 ≤ H) (v : Fin n → ℝ) :
    (sample ν n).real {w | ¬weightOK v w H} ≤ 5*gramPrice n B H := by
  have h1 : ∀ᵐ z ∂(ν:Measure ℝ), |z| ≤ B^2+1 := by
    filter_upwards [m.2.2] with z hz
    nlinarith [sq_nonneg (B-1/2)]
  have h2 : ∀ᵐ z ∂(ν:Measure ℝ), |z^2-1| ≤ B^2+1 := by
    filter_upwards [m.2.2] with z hz
    have l := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at l
    exact abs_le.mpr ⟨by nlinarith,by linarith⟩
  have hz : (∫ z,z^2-1 ∂(ν:Measure ℝ)) = 0 := by
    have i : Integrable (fun z => z^2) (ν:Measure ℝ) := by
      refine (integrable_const (B^2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [m.2.2] with z e
      simpa using pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [integral_sub i (integrable_const _),m.2.1,integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have a := weighted_core ν ho (fun z => z) measurable_id h1 m.1 v
  have b := weighted_core ν ho (fun z => z^2-1) (by fun_prop) h2 hz v
  have k₀ (i) (_ : i ∈ core v H) : |(1:ℝ)| ≤ H^2 := by rw [abs_one];nlinarith
  have k₁ (i) (hi : i ∈ core v H) : |v i| ≤ H^2 :=
    ((mem_filter.mp hi).2 : |v i| ≤ H).trans (by nlinarith)
  have k₂ (i) (hi : i ∈ core v H) : |(v i)^2| ≤ H^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (mem_filter.mp hi).2 2
  have join {X Y : Set (Fin n → ℝ)} {l r : ℝ}
      (hx : (sample ν n).real X ≤ l) (hy : (sample ν n).real Y ≤ r) :
      (sample ν n).real (X ∪ Y) ≤ l+r := (measureReal_union_le ..).trans (add_le_add hx hy)
  have o := join (a _ k₀) (join (a _ k₁) (join (b _ k₀) (join (b _ k₁) (b _ k₂))))
  refine le_trans (measureReal_mono ?_) (o.trans_eq (by ring))
  intro w hw
  simp only [Set.mem_union,Set.mem_setOf_eq,mul_one]
  by_contra! bad
  exact hw ⟨bad.1.le,bad.2.1.le,bad.2.2.1.le,bad.2.2.2.1.le,bad.2.2.2.2.le⟩
#print axioms weighted_tails
end OrdinaryWildThreeHalves.Calibration.Endpoints
