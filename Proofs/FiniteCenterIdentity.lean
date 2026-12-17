import FiniteRankCenter
import NativeSignedRankRows
open Real Set Filter MeasureTheory Finset Matrix
open scoped Topology BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian
set_option maxHeartbeats 600000
set_option maxRecDepth 1500

def fourthDraw {p:ℕ}(k:Tensor p 4)(w:RankDraw p):ℝ:=lin k (mark 4 w.1)
def pairedDraw {p:ℕ}(g:Slots p 3→Slots p 3→ℝ)(w:RankDraw p×RankDraw p):ℝ:=
  bil g (mark 3 w.1.1) (mark 3 w.2.1)+bil g (mark 3 w.2.1) (mark 3 w.1.1)

theorem rank_contractions {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(k:Tensor p 4)(g:Slots p 3→Slots p 3→ℝ):
    let μ:=rankCoupling P
    Integrable (fourthDraw k) μ ∧ Integrable (pairedDraw g) (μ.prod μ) ∧
    (∫w,fourthDraw k w ∂μ)=lin k (moment P 4) ∧ (∫w,pairedDraw g w ∂μ.prod μ)=2*bil g (moment P 3) (moment P 3):=by
  intro μ
  let ν:Measure (Vec p):=P
  let f:=fun w:Vec p×Vec p=>bil g (mark 3 w.1) (mark 3 w.2)
  let mf:RankDraw p×RankDraw p→Vec p×Vec p:=fun w=>(w.1.1,w.2.1)
  have fst:MeasurePreserving (Prod.fst:RankDraw p→Vec p) μ ν:=⟨measurable_fst,by simp [μ,ν,rankCoupling]⟩
  have both:MeasurePreserving mf (μ.prod μ) (ν.prod ν):=fst.prod fst
  have h4:Integrable (fun z:Vec p=>lin k (mark 4 z)) ν:=by
    unfold lin;exact integrable_finset_sum _ (fun i _=>(mark_int P mom (by decide:4≤6) i).const_mul _)
  have hb:Integrable f (ν.prod ν):=by
    unfold f bil;apply integrable_finset_sum;intro i _;apply integrable_finset_sum;intro j _
    exact ((mark_int P mom (by decide:3≤6) i).const_mul (g i j)).mul_prod (mark_int P mom (by decide:3≤6) j)
  have hm:Measurable f:=by unfold f bil mark;fun_prop
  have hf:Integrable (fun z=>f (mf z)) (μ.prod μ):=(both.integrable_comp hm.aestronglyMeasurable).2 hb
  have swap:=Measure.measurePreserving_swap (μ:=μ) (ν:=μ)
  have hf':Integrable (fun z=>f (mf z.swap)) (μ.prod μ):=(swap.integrable_comp (hm.comp both.measurable).aestronglyMeasurable).2 hf
  have eval:(∫w,f (mf w) ∂μ.prod μ)=bil g (moment P 3) (moment P 3):=by
    have ar:=integral_map (μ:=μ.prod μ) both.measurable.aemeasurable hm.aestronglyMeasurable
    rw [both.map_eq] at ar;exact ar.symm.trans (cubic_contract P mom g)
  have rev:(∫w:RankDraw p×RankDraw p,f (mf w.swap) ∂μ.prod μ)=∫w,f (mf w) ∂μ.prod μ:=by
    have o:=integral_map (μ:=μ.prod μ) swap.measurable.aemeasurable (hm.comp both.measurable).aestronglyMeasurable
    rw [swap.map_eq] at o;exact o.symm
  refine ⟨(fst.integrable_comp h4.aestronglyMeasurable).2 h4,hf.add hf',?_,?_⟩
  · change (∫w:RankDraw p,(fun x=>lin k (mark 4 x)) w.1 ∂(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p))=_
    rw [integral_fun_fst (fun x:Vec p=>lin k (mark 4 x)),measureReal_univ_eq_one,one_smul];exact fourth_contract P mom k
  · change (∫w,f (mf w)+f (mf w.swap) ∂μ.prod μ)=_
    rw [integral_add hf hf',rev,eval];ring

def finiteCorrection {p:ℕ}(P:RowLaw p)(c:ℝ)(k:Tensor p 4)(g:Slots p 3→Slots p 3→ℝ)(z t:ℝ):ℝ:=
  z*c+z*lin k (moment P 4)+(2*t)*bil g (moment P 3) (moment P 3)

def centerIntegrable {p:ℕ}(D:ℕ→PathDomain p→ℝ)(P:RowLaw p)(A:Mat p)(R:Entries p)(z:ℝ):Prop:=
  let μ:=rankCoupling P
  Integrable (fun w:RankDraw p=>fourthRemainder (D 1) R 0 z w.1 (A.mulVec w.2)) μ ∧
  Integrable (fun w:RankDraw p×RankDraw p=>pairedRemainder (D 2) R 0 z w.1.1 w.2.1 (A.mulVec w.1.2) (A.mulVec w.2.2)) (μ.prod μ)

theorem finite_center_identity {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(A:Mat p)(R:Entries p)
    (F G:ℕ→PathDomain p→ℝ)(z t c:ℝ)(k:Fourth p)(g:Paired p)
    (fj:centerIntegrable F P A R z)(gj:centerIntegrable G P A R z)
    (cf:∀v:PairRow p,paramRows 4 0 (fun w=>F 1 w-G 1 w) (z,v)=paramRows 4 0 (F 1) (z,v)-paramRows 4 0 (G 1) (z,v))
    (cp:∀v:PairRow p,paramRows 3 3 (fun w=>F 2 w-G 2 w) (z,v)=paramRows 3 3 (F 2) (z,v)-paramRows 3 3 (G 2) (z,v)):
    let μ:=rankCoupling P
    let D:=fun j w=>F j w-G j w
    finiteRankCenter F μ Prod.fst (fun u=>A.mulVec u.2) R z t-finiteRankCenter G μ Prod.fst (fun u=>A.mulVec u.2) R z t-
      finiteCorrection P c (k R) (g R) z t=
      (D 0 (((z,0),0),0)-z*c)+(z*(∫u:RankDraw p,fourthRemainder (D 1) R k z u.1 (A.mulVec u.2) ∂μ)+
      t*(∫u:RankDraw p×RankDraw p,pairedRemainder (D 2) R g z u.1.1 u.2.1 (A.mulVec u.1.2) (A.mulVec u.2.2) ∂μ.prod μ)):=by
  intro μ D
  let f:=fun (D:ℕ→PathDomain p→ℝ) (w:RankDraw p)=>fourthRemainder (D 1) R 0 z w.1 (A.mulVec w.2)
  let q:=fun (D:ℕ→PathDomain p→ℝ) (w:RankDraw p×RankDraw p)=>pairedRemainder (D 2) R 0 z w.1.1 w.2.1 (A.mulVec w.1.2) (A.mulVec w.2.2)
  obtain ⟨h4,h2,e4,e2⟩:=rank_contractions P mom (k R) (g R)
  have a(w:RankDraw p):fourthRemainder (D 1) R k z w.1 (A.mulVec w.2)=f F w-f G w-fourthDraw (k R) w:=by
    rw [fourth_remove, fourth_center_sub (F 1) (G 1) R z w.1 (A.mulVec w.2) (fun b=>cf _)];rfl
  have b(w:RankDraw p×RankDraw p):pairedRemainder (D 2) R g z w.1.1 w.2.1 (A.mulVec w.1.2) (A.mulVec w.2.2)=q F w-q G w-pairedDraw (g R) w:=by
    rw [pair_remove, pair_center_sub (F 2) (G 2) R z _ _ _ _ (fun a b=>cp _)];rfl
  simp_rw [a,b]
  have ff:Integrable (f F) μ:=fj.1
  have gf:Integrable (f G) μ:=gj.1
  have fp:Integrable (q F) (μ.prod μ):=fj.2
  have gp:Integrable (q G) (μ.prod μ):=gj.2
  have fsub:Integrable (fun w=>f F w-f G w) μ:=ff.sub gf
  have psub:Integrable (fun w=>q F w-q G w) (μ.prod μ):=fp.sub gp
  rw [integral_sub fsub h4,integral_sub ff gf,integral_sub psub h2,integral_sub fp gp,e4,e2]
  unfold finiteRankCenter finiteCorrection f q D;ring
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.finite_center_identity
