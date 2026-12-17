import ProjectionRows
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder MeasureTheory Real Finset
open scoped BigOperators

def slotMap {p k} (e:Fin k↪Fin p):Slot k→Slot p:=Sum.map e e
def signAt {k} (s:Vec k): Slot k→ℝ:=Sum.elim s (fun _=>1)
def wordSign {k} (s:Vec k) (w:List (Slot k)):ℝ:=(w.map (signAt s)).prod

theorem gradeMap {p k} (e:Fin k↪Fin p) (w:List (Slot k)):
    grade degree (w.map (slotMap e))=grade degree w:=by
  induction w with | nil=>rfl | cons j w ih=>cases j <;> simpa [grade,slotMap,degree] using ih

theorem featMapped {p k} (e:Fin k↪Fin p) (sg:Vec k) (hs:∀i,sg i*sg i=1) (x:Vec p) (j:Slot k):
    feature (selectOriented e sg x) j=signAt sg j*feature x (slotMap e j):=by
  cases j with
  | inl i=>rfl
  | inr i=>simp [feature,slotMap,signAt,selectOriented,mul_pow,show sg i^2=1 by simpa [pow_two] using hs i]

theorem cutMapped {p k} (e:Fin k↪Fin p) (sg:Vec k) (hs:∀i,sg i*sg i=1) (x:Vec p) (τ:ℝ):
    cutVec τ (selectOriented e sg x)=selectOriented e sg (cutVec τ x):=by
  funext j;change EndpointVariance.truncate τ (sg j*x (e j))=sg j*EndpointVariance.truncate τ (x (e j))
  simp only [EndpointVariance.truncate,abs_mul,absSign (hs j),one_mul];split <;> simp

theorem wordSignOfFn {k r} (s:Vec k)(w:Fin r→Slot k):wordSign s (List.ofFn w)=∏i,signAt s (w i):=by
  simp [wordSign,List.map_ofFn,List.prod_ofFn,Function.comp_def]

theorem mixMapped {p k r} (e:Fin k↪Fin p) (sg:Vec k) (hs:∀i,sg i*sg i=1) (w:Fin r→Slot k) (x:Vec p):
    mix w (selectOriented e sg x)=(∏i,signAt sg (w i))*mix (slotMap e ∘ w) x:=by
  simp only [mix,featMapped e sg hs,Finset.prod_mul_distrib,Function.comp_def]

private theorem measMix {p k} (w:Fin k→Slot p):Measurable (mix w):=by
  apply Finset.measurable_prod;intro i _
  cases h:w i <;> simp only [feature,h,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

private theorem measCut (p:ℕ) (τ:ℝ):Measurable (cutVec (p:=p) τ):=by
  apply measurable_pi_lambda;intro i
  exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const).comp (measurable_pi_apply i)

theorem rawFnLower {p k r} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Vec k) (hs:∀i,sg i*sg i=1) (w:Fin r→Slot k):
    raw (lowerLaw P e sg) w=(∏i,signAt sg (w i))*raw P (slotMap e ∘ w):=by
  unfold raw;rw [mappedIntegral _ _ _ _ (measMix w)];simp_rw [mixMapped e sg hs,integral_const_mul];ring

theorem cutFnLower {p k r} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Vec k) (hs:∀i,sg i*sg i=1) (τ:ℝ) (w:Fin r→Slot k):
    clipped (lowerLaw P e sg) w τ=(∏i,signAt sg (w i))*clipped P (slotMap e ∘ w) τ:=by
  unfold clipped;rw [mappedIntegral P e sg (fun x=>mix w (cutVec τ x)) ((measMix w).comp (measCut k τ))]
  simp_rw [cutMapped e sg hs,mixMapped e sg hs,integral_const_mul];ring

private theorem mixList {p} (w:List (Slot p)) (x:Vec p):mix w.get x=(w.map (feature x)).prod:=by
  rw [mix,←List.prod_ofFn]
  change (List.ofFn ((feature x) ∘ w.get)).prod=_
  rw [←List.map_ofFn,List.ofFn_get]

private theorem mappedMix {p k} (e:Fin k↪Fin p)(w:List (Slot k))(x:Vec p):
    mix (w.map (slotMap e)).get x=mix (slotMap e ∘ w.get) x:=by
  rw [mixList,List.map_map,mix,←List.prod_ofFn]
  change _=(List.ofFn (((feature x) ∘ (slotMap e)) ∘ w.get)).prod
  rw [←List.map_ofFn,List.ofFn_get]

theorem rawLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Vec k) (hs:∀i,sg i*sg i=1) (w:List (Slot k)):
    raw (lowerLaw P e sg) w.get=wordSign sg w*raw P (w.map (slotMap e)).get:=by
  have E:=rawFnLower P e sg hs w.get
  rw [←wordSignOfFn,List.ofFn_get] at E
  convert E using 2
  unfold raw
  simp only [mappedMix,List.length_map]

theorem cutRawLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Vec k) (hs:∀i,sg i*sg i=1) (τ:ℝ) (w:List (Slot k)):
    raw (clippedLaw (lowerLaw P e sg) τ) w.get=wordSign sg w*raw (clippedLaw P τ) (w.map (slotMap e)).get:=by
  rw [clippedRawEq,clippedRawEq]
  have E:=cutFnLower P e sg hs τ w.get
  rw [←wordSignOfFn,List.ofFn_get] at E
  convert E using 2
  unfold clipped;simp only [mappedMix,List.length_map]

theorem wordPowerLower {p k} (e:Fin k↪Fin p) (sg:Vec k) (f:List (Slot k)→ℝ) (F:List (Slot p)→ℝ)
    (compat:∀w,f w=wordSign sg w*F (w.map (slotMap e))) (j:ℕ) (w:List (Slot k)):
    wordPower f j w=wordSign sg w*wordPower F j (w.map (slotMap e)):=by
  induction j generalizing w with
  | zero=>cases w <;> simp [wordPower,wordSign]
  | succ j ih=>
    simp only [wordPower,List.length_map,Finset.mul_sum,←List.map_take,←List.map_drop,gradeMap]
    apply Finset.sum_congr rfl;intro i _
    have h:wordSign sg (w.take i)*wordSign sg (w.drop i)=wordSign sg w:=by
      simp [wordSign,←List.prod_append,←List.map_append,List.take_append_drop]
    split_ifs with c
    · rw [compat,ih,←h];ring
    · ring

theorem cwLowerRelated {p k} (P:RowLaw p) (Q:RowLaw k) (e:Fin k↪Fin p) (sg:Vec k)
    (h:∀w:List (Slot k),raw Q w.get=wordSign sg w*raw P (w.map (slotMap e)).get) (w:List (Slot k)):
    cw Q w=wordSign sg w*cw P (w.map (slotMap e)):=by
  simp only [cw,logRowExact,if_true,gradeMap,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;rw [wordPowerLower e sg _ (fun z=>raw P z.get) h];ring

theorem gWordLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Vec k) (w:List (Slot k)):
    gaussianWord (lowerLaw P e sg) w=wordSign sg w*gaussianWord P (w.map (slotMap e)):=by
  cases w with
  | nil=>simp [gaussianWord,wordSign]
  | cons a w=>cases w with
    | nil=>cases a <;> simp [gaussianWord,slotMap]
    | cons b w=>cases w with
      | nil=>cases a <;> cases b <;> simp [gaussianWord,slotMap,wordSign,signAt,correlLower] <;> ring
      | cons c w=>cases a <;> cases b <;> simp [gaussianWord,slotMap]

theorem QmLower {p k} (P:RowLaw p) (e:Fin k↪Fin p) (sg:Vec k) (hs:∀i,sg i*sg i=1) (τ:ℝ)(n m:ℕ)(w:List (Slot k)):
    Qm (lowerLaw P e sg) τ n m w=wordSign sg w*Qm P τ n m (w.map (slotMap e)):=by
  have h (v:List (Slot k)): scaled n (√n)⁻¹ (remainderLog (lowerLaw P e sg) (clippedLaw (lowerLaw P e sg) τ)) v=
      wordSign sg v*scaled n (√n)⁻¹ (remainderLog P (clippedLaw P τ)) (v.map (slotMap e)):=by
    simp only [scaled,remainderLog,gradeMap,cwLowerRelated _ _ _ _ (cutRawLower P e sg hs τ),gWordLower];ring
  simp only [Qm,wordExp,Finset.mul_sum];apply Finset.sum_congr rfl;intro r _;rw [wordPowerLower _ _ _ _ h];ring

end SelfNormalized.RowCoefficient
