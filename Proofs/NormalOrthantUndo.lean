import StandardizeNativeSigned
import DiagonalBoxWords
import LowerSignedEdgeworth
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalFrequency ShiftedInversion Cramer EmpiricalRankEvents EmpiricalReservoir GrowingGaussian
open ProjectedSandwich (factorLaw)
variable {Ω:Type*}[MeasurableSpace Ω]{p n:ℕ}

theorem units_lower (d:V p)(pos:∀j,0<d j)(s:Fin p→Bool)(t x:V p):
    units d x∈lowerEvent s (units d t)↔x∈lowerEvent s t:=by
  apply forall_congr';intro i
  change (if s i then d i*x i<d i*t i else d i*x i≤d i*t i)↔(if s i then x i<t i else x i≤t i)
  cases s i <;>simp [pos i]

theorem undo_lower_sample (μ:Measure Ω)(X:Ω→V p)(xm:Measurable X)(d:V p)(dp:∀j,0<d j)
    (s:Fin p→Bool)(t:V p):
    (transformedLaw (n:=n) μ (fun x=>units d (X x))).real (lowerEvent s (units d t))=
    (transformedLaw (n:=n) μ X).real (lowerEvent s t):=by
  have zm:Measurable (fun x=>units d (X x)):=(units_measurable d).comp xm
  rw [measureReal_def,measureReal_def,transformedLaw,transformedLaw,
      Measure.map_apply (normalizedSum_measurable _ zm) (lower_event_meas s _),
      Measure.map_apply (normalizedSum_measurable _ xm) (lower_event_meas s _)]
  congr 2;ext x
  have eq:normalizedSum (fun y=>units d (X y)) x=units d (normalizedSum X x):=by
    funext j;change (∑i,d j*X (x i) j)/_=d j*((∑i,X (x i) j)/_)
    rw [←Finset.mul_sum];ring
  simp only [Set.mem_preimage];rw [eq];exact units_lower d dp s t _

theorem undo_lower_gaussian (A:M p)(d:V p)(dp:∀j,0<d j)(s:Fin p→Bool)(t:V p):
    (factorLaw (scaleFactor d A)).real (lowerEvent s (units d t))=(factorLaw A).real (lowerEvent s t):=by
  have mm(B:M p):Measurable B.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  rw [measureReal_def,measureReal_def,factorLaw,factorLaw,
      Measure.map_apply (mm _) (lower_event_meas s _),Measure.map_apply (mm _) (lower_event_meas s _)]
  congr 2;ext x
  have eq:(scaleFactor d A).mulVec x=units d (A.mulVec x):=by ext i;simp [scaleFactor,Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,←Matrix.mulVec_mulVec,units]
  simp only [Set.mem_preimage];rw [eq];exact units_lower d dp s t _

theorem native_raw_factor (μ:Measure Ω)(Y:Ω→V p)(d:V p)(dp:∀j,0<d j)(U:M p)
    (fac:U*U.transpose=physicalGram μ (fun x=>units d (Y x))):
    let A:=scaleFactor (fun j=>(d j)⁻¹) U
    A*A.transpose=physicalGram μ Y ∧ scaleFactor d A=U:=by
  intro A
  have cf(i j):physicalGram μ (fun x=>units d (Y x)) i j=(d i*d j)*physicalGram μ Y i j:=by
    unfold physicalGram units;simp_rw [show ∀x,(d i*Y x i)*(d j*Y x j)=(d i*d j)*(Y x i*Y x j) by intro x;ring,integral_const_mul]
  have row(e:V p)(G:M p)(i j:Fin p):scaleFactor e G i j=e i*G i j:=by simp [scaleFactor,Matrix.diagonal_mul]
  have gram(e:V p)(G:M p)(i j:Fin p):(scaleFactor e G*(scaleFactor e G).transpose) i j=(e i*e j)*(G*G.transpose) i j:=by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply sum_congr rfl;intro l _;simp only [Matrix.transpose_apply,row];ring
  constructor
  · ext i j;dsimp only [A];rw [gram,fac,cf];field_simp [(dp i).ne',(dp j).ne']
  · ext i j;dsimp only [A];rw [row,row,←mul_assoc,mul_inv_cancel₀ (dp i).ne',one_mul]

theorem undo_lower_words (μ:Measure Ω)(Y:Ω→V p)(A:M p)(d:V p)(dp:∀j,0<d j)(t:V p):
    let Z:=fun x=>units d (Y x)
    (∑i,∑j,∑l,(∫x,Z x i*Z x j*Z x l ∂μ)*ddWord (factorBox (scaleFactor d A) (fun j=>Iic (units d t j))) [i,j,l] 0)=
    (∑i,∑j,∑l,(∫x,Y x i*Y x j*Y x l ∂μ)*ddWord (factorBox A (fun j=>Iic (t j))) [i,j,l] 0):=by
  intro Z;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro l _
  have eq:(∫x,Z x i*Z x j*Z x l ∂μ)=(d i*d j*d l)*(∫x,Y x i*Y x j*Y x l ∂μ):=by
    dsimp only [Z,units];simp_rw [show ∀x,d i*Y x i*(d j*Y x j)*(d l*Y x l)=(d i*d j*d l)*(Y x i*Y x j*Y x l) by intro x;ring,integral_const_mul]
  rw [eq];exact cubic_word_scale A d dp t i j l _
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.undo_lower_words
