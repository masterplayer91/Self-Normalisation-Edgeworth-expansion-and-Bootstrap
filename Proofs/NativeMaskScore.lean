import MaskedFittedCompletion
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalTwoBands
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]

def FrozenFit.shift {k N:ℕ}{δ:ℝ}(F:FrozenFit S k N δ)(q:Fin N→(EV k→L[ℝ]ℝ))(t:EV k):FrozenFit S k N δ:=
  {F with u:=fun j=>F.u j-q j t,a:=F.a+F.A (t,0)}
theorem FrozenFit.shift_mem {k N:ℕ}{δ:ℝ}(F:FrozenFit S k N δ)(g:EV k→EV k)(q:Fin N→(EV k→L[ℝ]ℝ))(t y:EV k)(s:S):
    y∈(F.shift q t).region g q s↔y+t∈F.region g q s:=by
  let T:=F.T s
  have eqn:F.a+F.A (y+t+T,s)=F.a+F.A (t,0)+F.A (y+T,s):=by
    calc _=F.a+F.A ((t,0)+(y+T,s)):=by simp [add_comm,add_left_comm,add_assoc]
         _=_:=by rw [map_add];abel
  change (∀j,q j (y+T-g (F.a+F.A (t,0)+F.A (y+T,s)))≤F.u j-q j t)↔
    (∀j,q j (y+t+T-g (F.a+F.A (y+t+T,s)))≤F.u j)
  rw [eqn];simp only [map_add,map_sub];constructor <;> intro v j <;> have w:=v j <;> linarith

def meanVec {p k d:ℕ}(F:Frame p k d)(μ:Measure (V p)):EV k:=(EuclideanSpace.equiv (Fin k) ℝ).symm (liftMean F μ)
theorem center_add_mean {p k d:ℕ}(F:Frame p k d)(μ:Measure (V p))(y:V p):centeredLift F μ y+meanVec F μ=rawLift F y:=by
  ext j
  change features F j y-liftMean F μ j+liftMean F μ j=features F j y
  ring

def shift_frozen {p k d n m:ℕ}[NeZero n](F:Frame p k d)(K:ℝ)(z:Rows n p)(l:V p)(mask:Fin m→Bool)
    (h:ℝ)(w:inactive mask→Fin n):EV k:=
     h • ((Fintype.card (active mask)) • meanVec F (keptRows K z l)+∑i:inactive mask,rawLift F (z (w i)+l))

theorem unfreeze_sum {p k d n m:ℕ}[NeZero n](F:Frame p k d)(K:ℝ)(z:Rows n p)(l:V p)(mask:Fin m→Bool)
    (h:ℝ)(b:Fin m→Fin n):
    h • ∑i:active mask,centeredLift F (keptRows K z l) (z (b i)+l)+shift_frozen F K z l mask h (fun i=>b i)=
    h • ∑i,rawLift F (z (b i)+l):=by
  let g:=fun i:Fin m=>rawLift F (z (b i)+l)
  let Y:=fun i:Fin m=>centeredLift F (keptRows K z l) (z (b i)+l)
  let t:=meanVec F (keptRows K z l)
  have c(i:Fin m):Y i+t=g i:=center_add_mean F _ _
  have comp(hi:active mask):g hi=Y hi+t:=(c hi).symm
  have cut:(∑i:active mask,g i)+(∑i:inactive mask,g i)=∑i,g i:=Fintype.sum_subtype_add_sum_subtype (fun i:Fin m=>mask i=true) g
  change h • ∑i:active mask,Y i+h • ((Fintype.card (active mask)) • t+∑i:inactive mask,g i)=h • ∑i,g i
  rw [←smul_add,←cut];congr 1
  simp_rw [comp];rw [sum_add_distrib,sum_const,card_univ];abel
end SelfNormalized.EmpiricalOrdinary.AnyBand
