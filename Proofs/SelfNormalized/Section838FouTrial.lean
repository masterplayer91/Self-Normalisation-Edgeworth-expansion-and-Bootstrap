import SelfNormalized.Section838FouExpansion
import SelfNormalized.Section838FouRow
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit
variable {n k p:ℕ}
def linearWave {k:ℕ} (a:Fin k→ℂ) (y:Vec k):ℂ:=∑j,a j*(y j:ℂ)
def quadraticWave {k:ℕ} (a:Fin k→ℂ) (t:ℝ) (y:Vec k):ℂ:=∑j,a j*(t:ℂ)/2*(y j:ℂ)^2

def zRow (a:Fin k→ℂ) (J:Fin k→Fin p) (x:Rows n p) (i:Fin n) :=
  linearWave a (centeredDesign J x i)
def dRow (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) (i:Fin n) :=
  quadraticWave a t (centeredDesign J x i)
def correction (a:Fin k→ℂ) (t:ℝ) := ∑j,a j*(t:ℂ)/2

namespace One
def skewSum (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p) : ℂ :=
  ∑ i, skew (zRow a J x i) (dRow a t J x i)

namespace Refit
variable {ν:ProbabilityMeasure ℝ} {B:ℝ}
open SelfNormalized.WildFitted (cubicPhase)
open Trilinear (cubicResponse centeredCDF)
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t q α:ℝ) (a:Fin k→ℂ)
def quadCoeff (i:Fin n):ℂ:=(∑j,a j)*(α:ℂ)*((gramResponse n P A q (outer (x i))/(n:ℝ):ℝ):ℂ)
def cubeCoeff (i:Fin n):ℂ:=(∑j,a j)*(α:ℂ)*(cubicResponse P A x q i:ℂ)
def disturbance (i:Fin n):=poly (quadCoeff P A x q α a i) (cubeCoeff P A x q α a i)

theorem trial_identity (w:Vec n) :
    (∑j,a j*(refitTrial P A J x t q α w j:ℂ))=correction a t+
      ∑i,((w i:ℂ)*zRow a J x i-((w i:ℂ)^2*dRow a t J x i-disturbance P A x q α a i (w i))):=by

  have h (j:Fin k) :
      refitTrial P A J x t q α w j=t/2+∑i,(w i*centeredDesign J x i j*
        (1-t/2*w i*centeredDesign J x i j)+
        α*((gramResponse n P A q (outer (x i))/n)*(w i^2-1)+
          cubicResponse P A x q i*(w i^3-1))):=by
    rw [fitted_phase,shift,sub_add_eq_add_sub,add_sub_assoc,←sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    have e:(x i (J j)-(∑h,x h (J j))/n)^2/n=(centeredDesign J x i j)^2:=by
      unfold centeredDesign
      rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
    unfold cubicPhase qRow cRow
    rw [e]
    ring
  let m:=fun i=>α*((gramResponse n P A q (outer (x i))/n)*(w i^2-1)+
      cubicResponse P A x q i*(w i^3-1))
  let d:=fun i j=>w i*centeredDesign J x i j*(1-t/2*w i*centeredDesign J x i j)+m i
  have e (j:Fin k) : refitTrial P A J x t q α w j=t/2+∑i,d i j:=h j
  simp only [e,Complex.ofReal_add,Complex.ofReal_sum,mul_add,Finset.mul_sum]
  rw [sum_add_distrib,sum_comm (f:=fun j i=>a j*(d i j:ℂ))]
  congr 1
  · unfold correction
    apply sum_congr rfl
    intro j _
    push_cast
    ring
  apply sum_congr rfl
  intro i _
  simp only [disturbance,poly,quadCoeff,cubeCoeff,zRow,dRow,linearWave,quadraticWave,
    Finset.mul_sum,Finset.sum_mul,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold d m
  push_cast
  ring
def trialCF (ν:ProbabilityMeasure ℝ):=
  ∫ w,Complex.exp (∑j,a j*(refitTrial P A J x t q α w j:ℂ)) ∂sample ν n

theorem factorize (ν:ProbabilityMeasure ℝ) :
    trialCF P A J x t q α a ν=Complex.exp (correction a t)*
      ∏i,moved ν (zRow a J x i) (dRow a t J x i) (disturbance P A x q α a i):=by
  let ms:∀_:Fin n,MeasureSpace ℝ:=fun _=>⟨(ν:Measure ℝ)⟩
  let sf:∀i,@SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume:=
    fun _=>inferInstanceAs (SigmaFinite (ν:Measure ℝ))
  let f:=fun i (w:ℝ)=>Complex.exp ((w:ℂ)*zRow a J x i-((w:ℂ)^2*dRow a t J x i-
    disturbance P A x q α a i w))
  unfold trialCF
  simp_rw [trial_identity,Complex.exp_add,Complex.exp_sum]
  rw [integral_const_mul]
  congr 1
  exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>ℝ) f ms sf
#print axioms factorize
def mass (ν:ProbabilityMeasure ℝ) (z d a b:ℂ):=
  max ‖moved ν z d (poly a b)‖ ‖G z d‖
def extra (ν:ProbabilityMeasure ℝ) :=
  ∑i,zRow a J x i * (quadCoeff P A x q α a i+
    cubeCoeff P A x q α a i*((∫w:ℝ,w^4 ∂(ν:Measure ℝ)):ℝ))

def proxyCF (ν:ProbabilityMeasure ℝ):=
  Complex.exp (correction a t)* (Complex.exp (∑i,core (zRow a J x i) (dRow a t J x i))*
    (1+(skewSum a t J x+extra P A J x q α a ν)))

def bill (B:ℝ) :=
  cost B (zRow a J x) (dRow a t J x)
    (fun i=>polyCost B (quadCoeff P A x q α a i) (cubeCoeff P A x q α a i))

def phasePrice (ν:ProbabilityMeasure ℝ):=
  ‖Complex.exp (correction a t)‖*
    ∏i,mass ν (zRow a J x i) (dRow a t J x i)
      (quadCoeff P A x q α a i) (cubeCoeff P A x q α a i)

theorem bill_nn (B:ℝ):0≤bill P A J x t q α a B:=by
  have :=price_pos;unfold bill cost;positivity

theorem trial_estimate (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν) :
    ‖trialCF P A J x t q α a ν-proxyCF P A J x t q α a ν‖ ≤
      phasePrice P A J x t q α a ν*bill P A J x t q α a B ∧
    ‖skewSum a t J x+extra P A J x q α a ν‖^2≤bill P A J x t q α a B:=by
  let z:=zRow a J x
  let d:=dRow a t J x
  let b:=quadCoeff P A x q α a
  let l:=cubeCoeff P A x q α a
  let g:=disturbance P A x q α a
  let m:=fun i=>mass ν (z i) (d i) (b i) (l i)
  let v:=fun i=>polyCost B (b i) (l i)
  have me:=product_estimate wt bn mm z d g v m (fun i=>centered_poly wt mm (b i) (l i))
    (fun _=>le_max_left ..) (fun _=>le_max_right ..)
  have e:(∑i,jet ν (z i) (d i) (g i))=skewSum a t J x+extra P A J x q α a ν:=by
    unfold jet g disturbance
    simp_rw [cov_poly wt mm]
    rw [sum_add_distrib];rfl
  rw [e] at me
  refine ⟨?_,me.2⟩
  rw [factorize,proxyCF,←mul_sub,norm_mul,phasePrice,mul_assoc]
  exact mul_le_mul_of_nonneg_left me.1 (norm_nonneg _)

#print axioms trial_estimate
end Refit
end One
end EvenFit
end OrdinaryWildThreeHalves
