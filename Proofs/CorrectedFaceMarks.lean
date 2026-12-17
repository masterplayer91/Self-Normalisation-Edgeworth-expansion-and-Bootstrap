import CorrectedOneSidedCrossing
import Mathlib.Probability.Variance
open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification EmpiricalCube
abbrev FaceIndex (p:ℕ):=(Fin p×Fin p) ⊕ ((Fin p×Fin p×Fin p) ⊕ Fin p)
abbrev faceCount (p:ℕ):=Fintype.card (FaceIndex p)
def faceSlot (p:ℕ):FaceIndex p ≃ Fin (faceCount p):=Fintype.equivFin _

/-- Only the cubic mark is cut. The actual numerator and raw scatter still
use every observation. A single tail probability will restore the uncut fit. -/
def faceCell {p:ℕ}(capped:Bool)(h:ℝ)(z:Vec p)(i:Fin (faceCount p)):ℝ:=
  match (faceSlot p).symm i with
  | .inl (a,b)=>z a*z b
  | .inr (.inl (a,b,c))=>if capped && decide (1<h*‖z‖) then 0 else h*z a*z b*z c
  | .inr (.inr a)=>z a

theorem faceCell_meas {p:ℕ}(c:Bool)(h:ℝ):Measurable (faceCell (p:=p) c h):=by
  apply measurable_pi_lambda;intro i;unfold faceCell;split <;>try fun_prop
  apply Measurable.ite _ measurable_const (by fun_prop)
  cases c <;> simp <;> exact measurableSet_setOf.mp (measurableSet_lt measurable_const (show Measurable (fun z:Vec p=>h*‖z‖) from by fun_prop))

theorem faceCell_control {p:ℕ}{h:ℝ}(hp:0≤h)(z:Vec p)(i):|faceCell true h z i|≤1+‖z‖^2:=by
  have b(j:Fin p):|z j|≤‖z‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
  unfold faceCell
  rcases eq:(faceSlot p).symm i with ⟨a,b'⟩|⟨a,b',c⟩|a
  · rw [abs_mul];nlinarith only [mul_le_mul (b a) (b b') (abs_nonneg _) (norm_nonneg _)]
  · by_cases good:h*‖z‖≤1
    · simp only [Bool.true_and,decide_eq_true_eq,not_lt.mpr good,if_false,abs_mul,abs_of_nonneg hp]
      have hc:h*|z a|≤1:=(mul_le_mul_of_nonneg_left (b _) hp).trans good
      apply le_trans (mul_le_mul (mul_le_mul hc (b _) (abs_nonneg _) zero_le_one) (b _) (abs_nonneg _) (by positivity)) _
      nlinarith
    · simp [not_le.mp good];positivity
  · nlinarith only [b a,sq_nonneg (‖z‖-1/2)]

def faceLoad {p:ℕ}:Vec (faceCount p)→L[ℝ](Whole p):=
  let T:Vec (faceCount p)→ₗ[ℝ](Whole p):={
    toFun:=fun x=>(((fun i j=>x (faceSlot p (.inl (i,j))),0),fun i j k=>x (faceSlot p (.inr (.inl (i,j,k))))),(fun i=>x (faceSlot p (.inr (.inr i))),0))
    map_add':=by intro x y;ext <;>simp
    map_smul':=by intro c x;ext <;>simp }
  T.toContinuousLinearMap

theorem faceLoad_norm (p:ℕ):‖@faceLoad p‖≤1:=by
  apply (@faceLoad p).opNorm_le_bound zero_le_one;intro x;rw [one_mul]
  change max (max (max _ ‖(0:ℝ)‖) _) (max _ ‖(0:ℝ)‖)≤‖x‖
  simp only [norm_zero,max_le_iff]
  have nn:=norm_nonneg x
  have ix(i:FaceIndex p):‖x (faceSlot p i)‖≤‖x‖:=norm_le_pi_norm _ _
  refine ⟨⟨⟨(pi_norm_le_iff_of_nonneg nn).2 (fun i=>(pi_norm_le_iff_of_nonneg nn).2 (fun j=>ix (.inl (i,j)))),nn⟩,?_⟩,⟨(pi_norm_le_iff_of_nonneg nn).2 (fun i=>ix (.inr (.inr i))),nn⟩⟩
  exact (pi_norm_le_iff_of_nonneg nn).2 (fun i=>(pi_norm_le_iff_of_nonneg nn).2 (fun j=>(pi_norm_le_iff_of_nonneg nn).2 (fun k=>ix (.inr (.inl (i,j,k))))))

variable {p:ℕ}{Ω:Type*}[MeasurableSpace Ω]
def meanFaceCell (μ:Measure Ω)(X:Ω→Vec p)(h:ℝ):Vec (faceCount p):=fun i=>∫v,faceCell true h (X v) i ∂μ
def centeredFaceCell (μ:Measure Ω)(X:Ω→Vec p)(h:ℝ)(v:Ω):Vec (faceCount p):=faceCell true h (X v)-meanFaceCell μ X h

theorem capped_face_moments (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(xm:Measurable X)
    (X4:Integrable (fun z=>‖X z‖^4) μ){h:ℝ}(hp:0≤h):
    let Y:=centeredFaceCell μ X h
    Measurable Y ∧ (∀j,MemLp (fun x=>Y x j) 2 μ) ∧ (∀j,∫x,Y x j ∂μ=0) ∧
      (∑j,∫x,(Y x j)^2 ∂μ)≤faceCount p*(2+2*∫z,‖X z‖^4 ∂μ):=by
  intro Y
  let f:=fun j (x:Ω)=>faceCell true h (X x) j
  have fm(j):Measurable (f j):=(measurable_pi_apply j).comp ((faceCell_meas true h).comp xm)
  have im:Integrable (fun x:Ω=>2+2*‖X x‖^4) μ:=(integrable_const _).add (X4.const_mul _)
  have pt(j)(x:Ω): (f j x)^2≤2+2*‖X x‖^4:=by
    have sq:=pow_le_pow_left₀ (abs_nonneg _) (faceCell_control hp (X x) j) 2
    rw [sq_abs] at sq;dsimp only [f];nlinarith only [sq,sq_nonneg (1-‖X x‖^2)]
  have fi(j):MemLp (f j) 2 μ:=by
    apply (memLp_two_iff_integrable_sq (fm j).aestronglyMeasurable).2
    have en(x:Ω):‖(f j x)^2‖≤2+2*‖X x‖^4:=by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f j x))];exact pt j x
    exact im.mono' ((fm j).pow_const (2:ℕ)).aestronglyMeasurable (ae_of_all _ en)
  refine ⟨((faceCell_meas true h).comp xm).sub measurable_const,fun j=>(fi j).sub (memLp_const _),?_,?_⟩
  · intro j;change (∫x,f j x-meanFaceCell μ X h j ∂μ)=0
    rw [integral_sub ((fi _).integrable (by norm_num)) (integrable_const _)];simp [f,meanFaceCell]
  · have load(j): (∫x,(Y x j)^2 ∂μ)≤2+2*∫z,‖X z‖^4 ∂μ:=by
      change (∫x,(f j x-(∫z,f j z ∂μ))^2 ∂μ)≤_
      rw [←variance_eq_integral (fm j).aemeasurable]
      apply (variance_le_expectation_sq (fm j).aestronglyMeasurable).trans
      calc (∫x,(f j x)^2 ∂μ)≤∫x,2+2*‖X x‖^4 ∂μ:=integral_mono (fi j).integrable_sq im (pt j)
           _=_:=by rw [integral_add (integrable_const _) (X4.const_mul _),integral_const_mul];simp
    apply (sum_le_sum (fun j _=>load j)).trans_eq
    simp [nsmul_eq_mul];ring
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.capped_face_moments
