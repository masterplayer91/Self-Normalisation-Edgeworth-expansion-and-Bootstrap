import SelfNormalized.Section835Products
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open WildCountSupport.Specification (correl)
open Base
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {w : Fin n → ℝ}

def pairScale (B : ℝ) (x : Rows n p) (j k : Fin p) := 16*(1+B^2)^2 * massPair x j k

def pairNoise (D B : ℝ) (x : Rows n p) : Set (Fin n → ℝ) :=
  {w | ∃ j k, 6*√(D*pairScale B x j k) ≤ |crossTotal (draw x w) j k - crossTotal (centered x) j k|}

theorem pairNoise_one [NeZero n] (wt : boundedWeights ν B) (dp : 0 < D)
    (x : Rows n p) (j k : Fin p) :
    (sample ν n).real {w | 6*√(D*pairScale B x j k) ≤
      |crossTotal (draw x w) j k - crossTotal (centered x) j k|} ≤ 2*exp (-9*D) := by
  let h := fun i => centered x i j*centered x i k
  let f := fun i (z : ℝ) => (z^2-1)*h i
  let b := fun i => (1+B^2)*|h i|
  have fm (i) : Measurable (f i) := by unfold f;fun_prop
  have fb (i) : ∀ᵐ z ∂(ν:Measure ℝ), |f i z| ≤ b i := by
    filter_upwards [wt.2.2] with z hz
    have l := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at l
    unfold f b
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith,by linarith⟩) (abs_nonneg _)
  have fz (i) : (∫ z, f i z ∂(ν:Measure ℝ)) = 0 := by
    have it : Integrable (fun z => z^2) (ν:Measure ℝ) := by
      refine (integrable_const (B^2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [wt.2.2] with z e
      simpa using pow_le_pow_left₀ (abs_nonneg _) e 2
    unfold f
    rw [integral_mul_const,integral_sub it (integrable_const _),wt.2.1,integral_const,
       measureReal_univ_eq_one,one_smul,sub_self,zero_mul]

  have eq (w : Fin n → ℝ) : crossTotal (draw x w) j k - crossTotal (centered x) j k =
      ∑ i,f i (w i) := by
    unfold crossTotal f h draw weighted
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have vp : 0 < pairScale B x j k := by unfold pairScale massPair rowFourth;positivity
  have cap : (∑ i,(b i)^2) ≤ pairScale B x j k := by
    have e (i) : (h i)^2 ≤ (centered x i j)^4+(centered x i k)^4 := by
      unfold h
      nlinarith only [sq_nonneg ((centered x i j)^2-(centered x i k)^2),
        sq_nonneg (centered x i j*centered x i k)]
    have u := sum_le_sum (s:=univ) (fun i _ => e i)
    rw [sum_add_distrib] at u
    change (∑ i,h i^2) ≤ rowFourth (centered x) j+rowFourth (centered x) k at u
    unfold b pairScale
    simp_rw [mul_pow,sq_abs,←mul_sum]
    rw [mul_comm 16,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold massPair
    linarith only [np,u,center_power x j,center_power x k]
  simp_rw [eq]
  exact product_tail ν f b fm fb fz vp cap dp

theorem pairNoise_prob [NeZero n] [NeZero p] (wt : boundedWeights ν B) (x : Rows n p) :
    (sample ν n).real (pairNoise (logSize n p) B x) ≤ 4/n := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have v : 2*exp (-9*logSize n p) ≤ 4/((n:ℝ)*p^2) :=
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans exp_grid
  unfold pairNoise
  simp_rw [Set.setOf_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (sum_le_sum (fun j _ => (measureReal_iUnion_fintype_le _).trans
    (sum_le_sum (fun k _ => (pairNoise_one wt dp x j k).trans v)))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  <;> ring
#print axioms pairNoise_prob
end OrdinaryWildThreeHalves.Calibration.Endpoints
