import AdaptiveLog
import CubicWords
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments CutProjection ProjectionDisk MomentJets RowCoefficient
private def term {p:ℕ} (K:List (Fin p)) (w:ℂ) (x:Vec p) : ℂ := w*(MomentJets.raw K x:ℂ)

private theorem ti {p:ℕ} (P:RowLaw p) (h:agreement 3 P P) (K:List (Fin p)) (hk:K.length≤3) (w:ℂ) :
    Integrable (term K w) (P:Measure (Vec p)) := ((h K hk).1.ofReal).const_mul w

private theorem te {p:ℕ} (P:RowLaw p) (K:List (Fin p)) (w:ℂ) :
    (∫ x,term K w x ∂(P:Measure _))=w*(∫ x,MomentJets.raw K x ∂(P:Measure _)) := by
  unfold term;rw [integral_const_mul,integral_complex_ofReal]

private theorem linear1 {p:ℕ} (J:Finset (Fin p)) (a:Fin p→ℂ) (x:Vec p) :
    linearForm J a x=∑ i ∈ J,term [i] (a i) x := by simp [linearForm,term,MomentJets.raw]

private theorem linear2 {p:ℕ} (J:Finset (Fin p)) (a:Fin p→ℂ) (x:Vec p) :
    (linearForm J a x)^2=∑ i ∈ J,∑ j ∈ J,term [i,j] (a i*a j) x := by
  simp only [linearForm,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  simp [term,MomentJets.raw];ring

private theorem linear3 {p:ℕ} (J:Finset (Fin p)) (a:Fin p→ℂ) (x:Vec p) :
    (linearForm J a x)^3=∑ i ∈ J,∑ j ∈ J,∑ k ∈ J,term [i,j,k] (a i*a j*a k) x := by
  rw [show (linearForm J a x)^3=(linearForm J a x)^2*linearForm J a x by ring,linear2]
  simp only [linearForm,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  simp [term,MomentJets.raw];ring

private theorem square1 {p:ℕ} (J:Finset (Fin p)) (c:Fin p→ℂ) (x:Vec p) :
    squareForm J c x=∑ j ∈ J,(term [j,j] (c j) x-c j) := by
  apply Finset.sum_congr rfl;intro j hj
  simp [term,MomentJets.raw];ring

private theorem cross {p:ℕ} (J:Finset (Fin p)) (a c:Fin p→ℂ) (x:Vec p) :
    linearForm J a x * squareForm J c x =
      ∑ i ∈ J,∑ j ∈ J,(term [i,j,j] (a i*c j) x-term [i] (a i*c j) x) := by
  unfold linearForm;rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  unfold squareForm;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  simp [term,MomentJets.raw];ring

/-- Literal mixed third moments, with the sign of the self-normalization term.
The centering of the diagonal scatter cancels through the zero mean. -/
theorem general_row_cubic {p} (P:RowLaw p) (J:Finset (Fin p)) (a b:Fin p→ℂ) {q M:ℝ}
    (hq:3≤q) (mom:momentBound P q M) (std:standardRows P) :
    let μ:Measure (Vec p):=P;let w:=averagedCoeffs μ (linearForm J a) (squareForm J b)
    w 0+w 1+w 2 = (∑i∈J,∑j∈J,a i*a j*(correl P i j:ℂ))/2
        +(∑i∈J,∑j∈J,a i*b j*(third P i j j:ℂ))+(∑i∈J,∑j∈J,∑k∈J,a i*a j*a k*(third P i j k:ℂ))/6 :=by
  intro μ w
  have h:=self_agreement P (D:=3) (by norm_num) (cubicMomentBound P hq mom)
  have first(i:Fin p) (u:ℂ):(∫x,term [i] u x ∂μ)=0:=by rw [te];simp [MomentJets.raw,(std i).1]
  have third' (i j k:Fin p) (u:ℂ):(∫x,term [i,j,k] u x ∂μ)=u*(third P i j k:ℂ):=by
    rw [te];simp [MomentJets.raw,third,mul_assoc]
  have X (i j:Fin p) : Integrable (fun x=>term [i,j,j] (a i*b j) x-term [i] (a i*b j) x) μ :=
    (ti P h _ (by simp) _).sub (ti P h _ (by simp) _)
  have X3 (i j k:Fin p) : Integrable (term [i,j,k] (a i*a j*a k)) μ := ti P h _ (by simp) _
  have sumX (i) := integrable_finset_sum J (fun j _=>X i j)
  have sum3 (i j) := integrable_finset_sum J (fun k _=>X3 i j k)
  have sum3' (i) := integrable_finset_sum J (fun j _=>sum3 i j)
  have cI : Integrable (fun x=>linearForm J a x*squareForm J b x) μ := by
    simpa only [cross] using integrable_finset_sum J (fun i _=>sumX i)
  have c3I : Integrable (fun x=>(linearForm J a x)^3) μ := by
    simpa only [linear3] using integrable_finset_sum J (fun i _=>sum3' i)
  have raw:=raw_projection_matching P J a b hq mom std
  have zer:w 0=0:=raw.1
  have quad:w 1=_:=raw.2.1
  rw [zer,zero_add,quad,add_assoc];congr 1
  change (∫x,linearForm J a x*squareForm J b x+(linearForm J a x)^3/6 ∂μ)=_
  rw [integral_add cI (c3I.div_const _),integral_div]
  simp_rw [cross,linear3,integral_finset_sum J (fun i _=>sumX i),integral_finset_sum J (fun i _=>sum3' i)]
  congr 1
  · apply Finset.sum_congr rfl;intro i _
    rw [integral_finset_sum J (fun j _=>X i j)]
    apply Finset.sum_congr rfl;intro j _
    rw [integral_sub (ti P h _ (by simp) _) (ti P h _ (by simp) _),third',first,sub_zero]
  · congr 1;apply Finset.sum_congr rfl;intro i _
    rw [integral_finset_sum J (fun j _=>sum3 i j)]
    apply Finset.sum_congr rfl;intro j _
    rw [integral_finset_sum J (fun k _=>X3 i j k)]
    exact Finset.sum_congr rfl fun k _=>third' _ _ _ _

def refQuad {p} (P:RowLaw p) (J:Finset (Fin p)) (z:Fin p→ℂ):ℂ := (∑i∈J,∑j∈J,z i*z j*(correl P i j:ℂ))/2
def firstTerm {p} (P:RowLaw p) (J:Finset (Fin p)) (t:Vec p) (z:Fin p→ℂ):ℂ :=
    (∑i∈J,∑j∈J,∑k∈J,z i*z j*z k*(third P i j k:ℂ))/6 -(∑i∈J,∑j∈J,z i*z j*(t j:ℂ)*(third P i j j:ℂ))/2

theorem signed_loads {p} (P:RowLaw p) (J:Finset (Fin p)) (t:Vec p) (z:Fin p→ℂ) (r:ℝ)
    {q M:ℝ} (hq:3≤q) (mom:momentBound P q M) (std:standardRows P) :
    let a:=fun i=>z i*(r:ℂ);let b:=fun i=> -(t i:ℂ)*z i*(r:ℂ)^2/2
    let w:=averagedCoeffs (P:Measure (Vec p)) (linearForm J a) (squareForm J b)
    w 0+w 1+w 2=(r:ℂ)^2*refQuad P J z+(r:ℂ)^3*firstTerm P J t z :=by
  intro a b w
  rw [general_row_cubic P J a b hq mom std]
  dsimp only [a,b,refQuad,firstTerm]

  have qeq:(∑ i∈J,∑j∈J,z i*r*(z j*r)*(correl P i j:ℂ))=(r:ℂ)^2*(∑ i∈J,∑j∈J,z i*z j*(correl P i j:ℂ)):=by
    simp_rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have meq:(∑i∈J,∑j∈J,z i*r*(-(t j:ℂ)*z j*(r:ℂ)^2/2)*(third P i j j:ℂ))=
      -((r:ℂ)^3/2)*(∑i∈J,∑j∈J,z i*z j*(t j:ℂ)*(third P i j j:ℂ)):=by
    simp_rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have teq:(∑i∈J,∑j∈J,∑k∈J,z i*r*(z j*r)*(z k*r)*(third P i j k:ℂ))=
      (r:ℂ)^3*(∑i∈J,∑j∈J,∑k∈J,z i*z j*z k*(third P i j k:ℂ)):=by
    simp_rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro k _;ring
  rw [qeq,meq,teq];ring

end SelfNormalized.FixedDimension
