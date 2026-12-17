import OperatorSpatialMaps
import FrozenMaskProbability
import FiniteContinuation
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalTwoBands
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]

/-- Frozen rows may determine the entire offset and the motion of the fit. -/
structure OperatorFrozenFit (S:Type)[NormedAddCommGroup S][NormedSpace ℝ S](k N:ℕ)(D:EV k→L[ℝ](EV k))(δ:ℝ) where
  u : Fin N→ℝ
  a : EV k
  T : S→L[ℝ](EV k)
  A : (EV k)×S→L[ℝ](EV k)
  e : ℝ
  tp : ‖T‖≤1
  aa : ‖A‖≤1
  ep : |e|≤δ
  es : 2*|e|≤1
  ax : ∀z,A (z,0)=e • D z

def OperatorFrozenFit.region {k N:ℕ}{D:EV k→L[ℝ](EV k)}{δ:ℝ}(F:OperatorFrozenFit S k N D δ)(g:EV k→EV k)(q:Fin N→(EV k→L[ℝ]ℝ))(s:S):Set (EV k):=
    {y|∀j,q j ((y+F.T s)-g (F.a+F.A (y+F.T s,s)))≤F.u j}

theorem OperatorFrozenFit.region_meas {k N:ℕ}{D:EV k→L[ℝ](EV k)}{δ:ℝ}(F:OperatorFrozenFit S k N D δ)(g:EV k→EV k)(cg:Continuous g)(q:Fin N→(EV k→L[ℝ]ℝ))(s:S):
    MeasurableSet (F.region g q s):=by
  unfold region;rw [setOf_forall];apply MeasurableSet.iInter;intro j
  apply measurableSet_le _ measurable_const;apply Continuous.measurable;fun_prop

def OperatorFrozenFit.shift {k N:ℕ}{D:EV k→L[ℝ](EV k)}{δ:ℝ}(F:OperatorFrozenFit S k N D δ)(q:Fin N→(EV k→L[ℝ]ℝ))(t:EV k):OperatorFrozenFit S k N D δ:=
  {F with u:=fun j=>F.u j-q j t,a:=F.a+F.A (t,0)}
theorem OperatorFrozenFit.shift_mem {k N:ℕ}{D:EV k→L[ℝ](EV k)}{δ:ℝ}(F:OperatorFrozenFit S k N D δ)(g:EV k→EV k)(q:Fin N→(EV k→L[ℝ]ℝ))(t y:EV k)(s:S):
    y∈(F.shift q t).region g q s↔y+t∈F.region g q s:=by
  let T:=F.T s
  have eqn:F.a+F.A (y+t+T,s)=F.a+F.A (t,0)+F.A (y+T,s):=by
    calc _=F.a+F.A ((t,0)+(y+T,s)):=by simp [add_comm,add_left_comm,add_assoc]
         _=_:=by rw [map_add];abel
  change (∀j,q j (y+T-g (F.a+F.A (t,0)+F.A (y+T,s)))≤F.u j-q j t)↔
    (∀j,q j (y+t+T-g (F.a+F.A (y+t+T,s)))≤F.u j)
  rw [eqn];simp only [map_add,map_sub];constructor <;> intro v j <;> have w:=v j <;> linarith

end SelfNormalized.EmpiricalOrdinary.AnyBand
