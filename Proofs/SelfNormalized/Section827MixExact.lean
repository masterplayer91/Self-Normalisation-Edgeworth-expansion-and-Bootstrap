import SelfNormalized.Section827PopMixInt
import SelfNormalized.Section827MixMark
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


def scatterPhase (z:RankPlane p) (x:Rows n p):ℂ:=
  ∏i,Complex.exp ((quad n z (x i):ℂ)*Complex.I)

theorem scatterPhase_sum (z:RankPlane p) (x:Rows n p):
    scatterPhase z x=Complex.exp ((↑(∑i,z.2 i*(point x).2 i):ℂ)*Complex.I):=by
  have q: (∑i,z.2 i*(point x).2 i)=∑i,quad n z (x i):=by
    simp only [point,quad]
    simp_rw [← mul_div_assoc,Finset.mul_sum,←Finset.sum_div]
    rw [Finset.sum_comm]
  rw [q,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rfl

def recovered (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  mixture P n z^n + (n:ℂ)*(mixQuartic P n z * mixture P n z^(n-1)) +
    (n.choose 2:ℂ)*(mixCubic P n z^2 * mixture P n z^(n-2))

theorem exact_arms (z:RankPlane p) (x:Rows n p):
    let f:=fun y=>mixArm (lin n z y) (quad n z y)
    let g:=fun y=>evenSymbol 1 (lin n z y) (quad n z y)
    let j:=fun y=>oddSymbol (lin n z y) (quad n z y)
    scatterPhase z x * evenPolynomial 1 x z =
      momentSum 0 (fun _=>1) f x+momentSum 1 g f x+momentSum 2 j f x:=by
  intro f g j
  have e:(∏i,f (x i))=scatterPhase z x*gaussCF x z:=by
    unfold f mixArm
    rw [Finset.prod_mul_distrib,mul_comm]
    rfl
  rw [evenPolynomial,mul_add,mul_add]
  have p0:momentSum 0 (fun _=>1) f x=scatterPhase z x*gaussCF x z:=by
    simp only [momentSum,Finset.powersetCard_zero,Finset.sum_singleton,
      Finset.prod_empty,one_mul,e]
  rw [p0]
  congr 1
  · congr 1
    rw [polynomialLayer,Finset.mul_sum,momentSum]
    refine Finset.sum_congr rfl (fun D _=>?_)
    rw [e,baseCorrection,if_pos rfl,mul_left_comm]
    rfl
  · rw [polynomialLayer,Finset.mul_sum,momentSum]
    refine Finset.sum_congr rfl (fun D _=>?_)
    rw [e,baseCorrection,if_neg (by decide:2≠1),if_pos rfl,mul_left_comm]
    rfl

/-- The same fitted polynomial, tilted by the observed scatter, gives
the population coefficients exactly. The distinct pair retains its binomial count. -/
theorem fitted_polynomial_mean [NeZero p] (hm:momentBound P 6 M) (n:ℕ) (z:RankPlane p):
    Integrable (fun x=>scatterPhase z x * evenPolynomial 1 x z) (sample P n) ∧
    (∫x,scatterPhase z x * evenPolynomial 1 x z ∂sample P n)=recovered P n z:=by
  let f:=fun y=>mixArm (lin n z y) (quad n z y)
  let g:=fun y=>evenSymbol 1 (lin n z y) (quad n z y)
  let j:=fun y=>oddSymbol (lin n z y) (quad n z y)
  have fi:=mixArm_int P n z
  obtain ⟨i₀,e₀⟩:=moment_sum_integral P (h:=fun _=>1) fi (by simpa using fi) n 0
  obtain ⟨i₁,e₁⟩:=moment_sum_integral P (h:=g) fi (mixQuartic_int hm n z) n 1
  obtain ⟨i₂,e₂⟩:=moment_sum_integral P (h:=j) fi (mixCubic_int hm n z) n 2
  have eq:(fun x:Rows n p=>scatterPhase z x * evenPolynomial 1 x z)=
      fun x=>momentSum 0 (fun _=>1) f x+momentSum 1 g f x+momentSum 2 j f x:=
    funext (exact_arms z)
  rw [eq]
  refine ⟨(i₀.add i₁).add i₂,?_⟩
  refine (integral_add (i₀.add i₁) i₂).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i₀ i₁,e₀,e₁,e₂]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,
    Nat.choose_one_right,pow_one]
  rfl

#print axioms fitted_polynomial_mean

end SelfNormalized.TwoRunBounds.Pop
end
