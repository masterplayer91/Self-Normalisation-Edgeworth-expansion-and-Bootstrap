import SelfNormalized.Section827SymmetryPairs
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Cramer

def rawLin (s:NumSpace p) (y:Fin p→ℝ):ℝ:=∑i,s i*rawFeature p 4 i y

def samplePower (s:NumSpace p) (x:Rows n p) (l:ℕ):ℝ:=
  (∑i,rawLin s (x i)^l)/(n:ℝ)

def sampleDirection (s:NumSpace p) (x:Rows n p):ScatterSpace p:=
  fun j=>(∑i,rawLin s (x i)*rawFeature p 4 j (x i))/(n:ℝ)

theorem sample_second (s:NumSpace p) (x:Rows n p) (t:ScatterSpace p):
    gaussCF x (s,t)=rowNormal (√(samplePower s x 2)):=by
  have nn:0≤samplePower s x 2:=by unfold samplePower;positivity
  rw [rowNormal,Real.sq_sqrt nn]
  simp only [gaussCF,gaussArm,rowNormal,←Complex.ofReal_prod,←Real.exp_sum,←Finset.sum_div,
    Finset.sum_neg_distrib,phaseS,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),
    samplePower,rawLin]

theorem sample_quartic (s:NumSpace p) (x:Rows n p) (t:ScatterSpace p):
    (∑i,jetQuartic 1 x (s,t) i)= -(samplePower s x 4:ℂ)/12/(n:ℂ):=by
  have q:(↑(√(n:ℝ)):ℂ)^4=(n:ℂ)^2:=by
    rw [show 4=2*2 from rfl,pow_mul,←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  simp only [samplePower,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_natCast,Finset.sum_div,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  change evenSymbol 1 (rawLin s (x i)/√(n:ℝ)) _=_
  simp only [evenSymbol,Complex.ofReal_one,sub_self,neg_zero,zero_mul,mul_zero,zero_div,
    sub_zero,zero_add,Complex.ofReal_div,div_pow,q]
  ring

theorem sample_phase (s:NumSpace p) (x:Rows n p) (t:ScatterSpace p):
    (∑j,t j*sampleDirection s x j) = ∑i,rawLin s (x i)*phaseT x (s,t) i:=by
  simp only [sampleDirection,phaseT,←mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sample_cubic (s:NumSpace p) (x:Rows n p) (t:ScatterSpace p):
    (∑i,jetCubic x (s,t) i)=
      (-(↑(∑j,t j*sampleDirection s x j):ℂ)-Complex.I*(samplePower s x 3:ℂ)/6)/√(n:ℝ):=by
  have q:(↑(√(n:ℝ)):ℂ)^3=(n:ℂ)*↑(√(n:ℝ)):=by
    rw [pow_succ,←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg n),Complex.ofReal_natCast]
  simp only [sample_phase,samplePower,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_mul,Finset.sum_div,←Finset.sum_neg_distrib,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  change oddSymbol (rawLin s (x i)/√(n:ℝ)) _=_
  simp only [oddSymbol,Complex.ofReal_div,div_pow,q]
  ring

#print axioms sample_cubic

end SelfNormalized.TwoRunBounds
end
