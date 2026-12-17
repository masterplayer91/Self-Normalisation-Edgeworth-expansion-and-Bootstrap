import SelfNormalized.Section837Multiply
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {v : Fin n → ℝ} {s β : ℝ}

theorem weighted_average [NeZero n] (x : Rows n p) (v : Fin n → ℝ) (j : Fin p) :
    (∑ i,v i^2 * centered x i j)/n = vectorMean (draw x (squaresNoise v)) j := by
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : ∑ i, centered x i j = 0 := by
    simp only [centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    <;> ring
  change _ = (∑ i,(v i^2-1)*centered x i j)/(n:ℝ)
  simp only [sub_mul,one_mul,sum_sub_distrib,h,sub_zero]

def pairError (x : Rows n p) (v : Fin n → ℝ) (a b : Fin p) :=
  (∑ i,(draw x v i a*draw x v i b - v i^2*(x i a*x i b)))/n

theorem pair_expansion [NeZero n] (x : Rows n p) (v : Fin n → ℝ) (a b : Fin p) :
    pairError x v a b =
     -(vectorMean x a*vectorMean (draw x (squaresNoise v)) b +
       vectorMean x b*vectorMean (draw x (squaresNoise v)) a +
       ((∑ i,v i^2)/n)*(vectorMean x a*vectorMean x b)) := by
  rw [← weighted_average,← weighted_average]
  unfold pairError
  simp only [sum_div,mul_sum,sum_mul,← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold draw weighted centered vectorMean empirical
  ring

theorem pair_bound [NeZero n] (bv : ∀ i, |v i| ≤ B) (x : Rows n p) (a b : Fin p) :
    let d := fun i => (1+B^2)*(vectorMean x i)^2 +
      (vectorMean (draw x (squaresNoise v)) i)^2
    |pairError x v a b| ≤ d a+d b := by
  intro d
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h : |(∑ i,v i^2)/(n:ℝ)| ≤ B^2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ np]
    have t := sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (bv i) 2)
    simpa only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (B^2)] using t
  have prod (x y : ℝ) : |x*y| ≤ x^2+y^2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y]
  rw [pair_expansion,abs_neg]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add (prod _ _) (prod _ _)))
      ((abs_mul _ _).le.trans (mul_le_mul h (prod _ _) (abs_nonneg _) (sq_nonneg _)))).trans
  unfold d
  exact le_of_eq (by ring)
#print axioms pair_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
