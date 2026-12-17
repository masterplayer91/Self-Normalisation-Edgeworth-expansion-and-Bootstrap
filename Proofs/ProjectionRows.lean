import CommonSigned
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder MeasureTheory Real Finset
open scoped BigOperators

def lowerLaw {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Fin k→ℝ):RowLaw k:=
  P.map (measurableOriented e sg).aemeasurable

theorem absSign {a:ℝ} (h:a*a=1): |a|=1:=by
  rcases (mul_self_eq_one_iff.mp h) with h|h <;> simp [h]

theorem mappedIntegral {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Fin k→ℝ)
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (f:Vec k→E) (mf:Measurable f) :
    ∫x,f x ∂(lowerLaw P e sg:Measure (Vec k))=∫x,f (selectOriented e sg x) ∂(P:Measure (Vec p)):=by
  exact integral_map (measurableOriented e sg).aemeasurable mf.aestronglyMeasurable

theorem correlLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Fin k→ℝ) (i j:Fin k):
    correl (lowerLaw P e sg) i j=sg i*sg j*correl P (e i) (e j):=by
  unfold correl
  rw [mappedIntegral P e sg (fun x=>x i*x j) (by fun_prop),←integral_const_mul]
  congr 1;funext x;dsimp [selectOriented];ring

theorem standardLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Fin k→ℝ) (hs:∀i,sg i*sg i=1)
    (st:standardRows P):standardRows (lowerLaw P e sg):=by
  intro i
  rw [mappedIntegral P e sg (fun x=>x i) (measurable_pi_apply i),correlLower,hs,(st (e i)).2]
  change (∫x,sg i*x (e i) ∂(P:Measure (Vec p)))=0 ∧ _
  rw [integral_const_mul,(st (e i)).1];simp

theorem momentLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Fin k→ℝ) (hs:∀i,sg i*sg i=1)
    {q M:ℝ} (mom:momentBound P q M):momentBound (lowerLaw P e sg) q M:=by
  intro i
  have mf:Measurable (fun x:Vec k=>|x i|^q):=by fun_prop
  have h (x:Vec p):|(selectOriented e sg x) i|^q=|x (e i)|^q:=by simp [selectOriented,abs_mul,absSign (hs i)]
  constructor
  · apply (integrable_map_measure mf.aestronglyMeasurable (measurableOriented e sg).aemeasurable).mpr
    simpa only [Function.comp_def,h] using (mom (e i)).1
  · rw [mappedIntegral P e sg _ mf];simpa only [h] using (mom (e i)).2

def liftVector {p k} (e:Fin k↪Fin p) (u:Vec k) (j:Fin p):ℝ:=∑i, if e i=j then u i else 0
@[simp] theorem liftAt {p k} (e:Fin k↪Fin p) (u:Vec k) (i:Fin k):liftVector e u (e i)=u i:=by
  simp [liftVector,e.injective.eq_iff]

theorem liftOff {p k} (e:Fin k↪Fin p) (u:Vec k) (j:Fin p) (hj:j∉Finset.univ.map e):liftVector e u j=0:=by
  classical
  apply Finset.sum_eq_zero;intro i _
  have h:e i≠j:=fun he=>hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  simp [h]

theorem sumLift {p k} (e:Fin k↪Fin p) (f:Fin p→ℝ) (hf:∀j,j∉Finset.univ.map e→f j=0):
    ∑j:Fin p,f j=∑i:Fin k,f (e i):=by
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun j _ h=>hf j h),Finset.sum_map]

theorem spectralLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Fin k→ℝ) (hs:∀i,sg i*sg i=1)
    {κ K:ℝ} (sp:spectralBounds P κ K):spectralBounds (lowerLaw P e sg) κ K:=by
  classical
  intro u
  let z:=liftVector e (fun i=>sg i*u i)
  have zo (j:Fin p) (h:j∉Finset.univ.map e):z j=0:=liftOff _ _ _ h
  have zi (i:Fin k):z (e i)=sg i*u i:=liftAt _ _ _
  have N:(∑j,z j^2)=∑i,u i^2:=by
    rw [sumLift e _ (fun j hj=>by simp [zo _ hj])];apply Finset.sum_congr rfl;intro i _
    rw [zi,mul_pow,show sg i^2=1 by simpa [pow_two] using hs i,one_mul]
  have E:(∑i,∑j,z i*correl P i j*z j)=∑i,∑j,u i*correl (lowerLaw P e sg) i j*u j:=by
    rw [sumLift e _ (fun i hi=>by simp [zo _ hi])];apply Finset.sum_congr rfl;intro i _
    rw [sumLift e _ (fun j hj=>by simp [zo _ hj])];apply Finset.sum_congr rfl;intro j _
    rw [zi,zi,correlLower];ring
  simpa only [←N,←E] using sp z

theorem gapLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Fin k→ℝ) (hs:∀i,sg i*sg i=1)
    {m:ℕ} {b ρ:ℝ} (gap:projectedGap P m b ρ):projectedGap (lowerLaw P e sg) m b ρ:=by
  classical
  intro J hJ hcard u v scale
  let U:=liftVector e (fun i=>sg i*u i)
  let V:=liftVector e v
  have norm:(∑j∈J.map e,((U j)^2+(V j)^2))=∑i∈J,((u i)^2+(v i)^2):=by
    rw [Finset.sum_map];apply Finset.sum_congr rfl;intro i _
    dsimp only [U,V,Function.comp_apply];rw [liftAt,liftAt,mul_pow,show sg i^2=1 by simpa [pow_two] using hs i,one_mul]
  have phases (x:Vec p):(∑j∈J.map e,(U j*x j + V j*(x j^2-1)))=
      ∑i∈J,(u i*selectOriented e sg x i+v i*((selectOriented e sg x i)^2-1)):=by
    rw [Finset.sum_map];apply Finset.sum_congr rfl;intro i _
    dsimp only [U,V,Function.comp_apply,selectOriented];rw [liftAt,liftAt,mul_pow,show sg i^2=1 by simpa [pow_two] using hs i,one_mul];ring
  have h:=gap (J.map e) hJ.map (by simpa) U V (by simpa only [norm] using scale)
  rw [mappedIntegral P e sg _ (by fun_prop)]
  simpa only [phases] using h

end SelfNormalized.RowCoefficient
