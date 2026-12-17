import PopulationPolynomials
import ProjectedIid
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder GrowingGaussian Real MeasureTheory Set
open scoped BigOperators ENNReal

private theorem densityTerms {p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ} (hk:0<κ) (hK:0<K) (std:standardRows P) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j) (T:Terms p) :
    represented (fun B=>(T.map (fun t=>t.1*evalWord (gaussianBoundary A B) t.2 0)).sum):=by
  let R:=A*A.transpose
  obtain ⟨iv,_,lower,_,_⟩:=population_precision P A hk hK std sp fac
  induction T with
  | nil=>exact ⟨0,measurable_const,integrable_zero _ _ _,by simp⟩
  | cons t T ih=>
    obtain ⟨Q,mQ,iQ,eQ⟩:=gaussian_word_density A R⁻¹ iv K⁻¹ (inv_pos.mpr hK) lower t.2
    have hm:Measurable (shape R⁻¹):=by unfold shape GaussianOrthant.bil;fun_prop
    obtain ⟨g,mg,ig,eg⟩:=ih
    let f:=fun y=>Q 0 y*shape R⁻¹ y
    have mf:Measurable f:=(mQ.spatialMeas 0).mul hm
    refine ⟨fun y=>t.1*f y+g y,(measurable_const.mul mf).add mg,(iQ.const_mul _).add ig,?_⟩
    intro B hB
    dsimp only at eg
    change t.1*evalWord (gaussianBoundary A B) t.2 0+(T.map (fun a=>a.1*evalWord (gaussianBoundary A B) a.2 0)).sum=_
    rw [eg B hB,eQ B hB,integral_add (iQ.const_mul _).restrict ig.restrict,integral_const_mul]

private theorem expEmpty {p} (f:List (Slot p)→ℝ) (m:ℕ):wordExp f m []=1:=by
  rw [wordExp,Finset.sum_range_succ'];simp [wordPower,grade]

theorem testedQmMass {p} (P:RowLaw p) (A:Fin p→Fin p→ℝ) (τ:ℝ) (n m:ℕ):
    testedQm P τ n m A univ=1:=by
  have b:gaussianBoundary A univ=fun _=>1:=by
    funext u;simp [gaussianBoundary]
  have ne (w:List (Slot p)) (hn:w≠[]):evalWord (fun _ : Params p=>(1:ℝ)) w 0=0:=by
    have e (v:List (Slot p)) (hv:v≠[]):evalWord (fun _ : Params p=>(1:ℝ)) v=(fun _=>0):=by
      induction v with
      | nil=>contradiction
      | cons j v ih=>
        by_cases vn:v=[]
        · subst v;funext z;simp [evalWord,partialSlot,deriv_const]
        · simp only [evalWord,ih vn];funext z;simp [partialSlot,deriv_const]
    rw [e w hn]
  have eq (w:List (Slot p)): Qm P τ n m w*evalWord (gaussianBoundary A univ) w 0=
      wordCoefficient ([(1,[])]:Terms p) w*(fun _ :List (Slot p)=>(1:ℝ)) w:=by
    by_cases e:w=[]
    · subst w;rw [b];simp [Qm,expEmpty,evalWord,wordCoefficient]
    · simp [b,ne w e,wordCoefficient,e,Ne.symm e]
  rw [testedQm];simp_rw [eq]
  rw [termsAction _ _ _ (by simp [grade])];norm_num

/-- One pair of finite positive measures realizes the actual Q_m on every
Borel set and every oriented projected intersection; normalized total mass. -/
theorem commonSignedQm {p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ} (hk:0<κ) (hK:0<K) (std:standardRows P) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j) (τ:ℝ) (n m:ℕ):
    ∃ U V:Measure (Vec p), IsFiniteMeasure U ∧ IsFiniteMeasure V ∧ U.real univ-V.real univ=1 ∧
      (∀S,MeasurableSet S→U.real S-V.real S=testedQm P τ n m A S) ∧
      (∀(J:Finset (Fin p)) (s t:Vec p), (∀i,s i*s i=1) →
        U.real (faceSet J s t)-V.real (faceSet J s t)=
          ((iidMomentTerms P τ n m).map (fun e=>e.1*evalWord (gaussianBoundary A (faceSet J s t)) e.2 0)).sum):=by
  let T:Terms p:=allQmTerms P τ n m
  have eq (S:Set (Vec p)):
       (T.map (fun t=>t.1*evalWord (gaussianBoundary A S) t.2 0)).sum=testedQm P τ n m A S:=by
    have flat {α β:Type} (L:List α) (f:α→List β) (g:β→ℝ):
        ((L.flatMap f).map g).sum=(L.map fun x=>((f x).map g).sum).sum:=by
      induction L with | nil=>simp | cons x xs ih=>simp [ih]
    dsimp only [T,allQmTerms]
    rw [flat,←List.sum_toFinset _ List.nodup_range,show (List.range (m+1)).toFinset=Finset.range (m+1) by ext i;simp]
    exact QmTermsAtRectangle P std τ n m A S
  obtain ⟨f,mf,if',all⟩:=densityTerms P A hk hK std sp fac T
  let U:Measure (Vec p):=volume.withDensity (fun x=>ENNReal.ofReal (f x))
  let V:Measure (Vec p):=volume.withDensity (fun x=>ENNReal.ofReal (-f x))
  dsimp only at all
  have signed (S:Set (Vec p)) (hS:MeasurableSet S): U.real S-V.real S=testedQm P τ n m A S:=by
    rw [←eq S,all S hS,integral_eq_lintegral_pos_part_sub_lintegral_neg_part if'.restrict]
    simp only [U,V,measureReal_def,withDensity_apply _ hS]
  obtain ⟨iv,_,lower,_,_⟩:=population_precision P A hk hK std sp fac
  refine ⟨U,V,isFiniteMeasure_withDensity_ofReal if'.2,isFiniteMeasure_withDensity_ofReal if'.neg.2,
    (signed univ MeasurableSet.univ).trans (testedQmMass P A τ n m),signed,?_⟩
  intro J s t sg
  apply (signed _ ?_).trans (iid_terms_at_face P std τ n m A (A*A.transpose)⁻¹ iv (inv_pos.mpr hK) lower J s t sg).symm
  simp only [faceSet,Set.setOf_forall]
  apply MeasurableSet.iInter;intro i;apply MeasurableSet.iInter;intro _
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_pi_apply i))

/-- Sign-old/coordinate selection map shared by the sample, the Gaussian and
both parts of the intermediate signed measure. Injectivity is unnecessary
for a pushforward; it may be imposed to enumerate compatible face choices. -/
def selectOriented {p k} (sel:Fin k→Fin p) (sg:Fin k→ℝ) (x:Vec p):Vec k:=fun i=>sg i*x (sel i)

theorem measurableOriented {p k} (sel:Fin k→Fin p) (sg:Fin k→ℝ):Measurable (selectOriented sel sg):=by
  apply measurable_pi_lambda;intro i;exact measurable_const.mul (measurable_pi_apply _)

theorem orientedSignedMarginal {p k} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (τ:ℝ) (n m:ℕ)
    (U V:Measure (Vec p)) (eq:∀S,MeasurableSet S→U.real S-V.real S=testedQm P τ n m A S)
    (sel:Fin k→Fin p) (sg:Fin k→ℝ) (B:Set (Vec k)) (hB:MeasurableSet B):
    (U.map (selectOriented sel sg)).real B-(V.map (selectOriented sel sg)).real B=
      testedQm P τ n m A ((selectOriented sel sg) ⁻¹' B):=by
  rw [map_measureReal_apply (measurableOriented sel sg) hB,
    map_measureReal_apply (measurableOriented sel sg) hB]
  apply eq;exact (measurableOriented sel sg) hB

end SelfNormalized.RowCoefficient
