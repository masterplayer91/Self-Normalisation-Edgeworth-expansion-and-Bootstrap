import PositiveGaussianMark
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology Classical
noncomputable section
namespace SelfNormalized.SignedGaussianMark
open Occupancy MarkedRoot Specification Experiments EmpiricalRankEvents EmpiricalContamination
abbrev Ω:=ℝ×Bool
def coin:Measure Bool:=(PMF.uniformOfFintype Bool).toMeasure
instance:IsProbabilityMeasure coin:=PMF.toMeasure.isProbabilityMeasure _
def μ:Measure Ω:=N01.prod coin
instance:IsProbabilityMeasure μ:=Measure.prod.instIsProbabilityMeasure _ _
def Y(z:Ω):Vec 1:=fun _=>z.1
def Z(A:ℝ)(z:Ω):Vec 1:=fun _=>z.1+(if z.2 then A else -A)
theorem ym:Measurable Y:=by unfold Y;fun_prop
theorem zm(A:ℝ):Measurable (Z A):=by
 unfold Z;apply measurable_pi_lambda;intro i
 exact measurable_fst.add (Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const measurable_const)
theorem eval (n:ℕ)(i:Fin n):MeasurePreserving (fun z:Fin n→Ω=>z i) (Measure.pi (fun _:Fin n=>μ)) μ:=by
 constructor
 · exact measurable_pi_apply i
 · ext S hS
   rw [Measure.map_apply (measurable_pi_apply i) hS]
   change (Measure.pi (fun _:Fin n=>μ)) ((Function.eval i) ⁻¹' S)=μ S
   rw [←univ_pi_update_univ,Measure.pi_pi]
   have e(j:Fin n):μ (Function.update (fun _:Fin n=>univ) i S j)=if j=i then μ S else 1:=by by_cases h:j=i <;> simp [h,Function.update]
   simp [e]
theorem one {η a ε:ℝ}(ep:0<η)(eu:η≤1/2)(ap:0<a)(au:a≤0.53)(εp:0<ε):
 ∃K:ℝ,1≤K ∧ ∀ᶠ m:ℕ in atTop,let n:=m+1
 ∀(i:Fin n)(j:Method),fixedMass μ Y (Z (K*sqrt n)) {x|rule j η x a} {i}≤1/2+ε:=by
 obtain ⟨K,kp,H⟩:=PositiveGaussianMark.probability ep eu ap au εp
 refine ⟨K,kp,?_⟩
 filter_upwards [H] with m hh
 intro n i j
 let A:=K*sqrt n
 let ev:Set (Fin n→ℝ):={g|rule j η (sample g {i} A 0) a}
 let D:=Measure.pi (fun _:Fin n=>μ)
 let G: (Fin n→Ω)→Fin n→ℝ:=fun z k=>(z k).1
 have gm:MeasurePreserving G D (gaussianColumn n):=measurePreserving_pi _ _ (fun _=>show MeasurePreserving Prod.fst μ N01 from ⟨measurable_fst,by simp only [μ,Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul]⟩)
 have sm:MeasurePreserving (fun z:Fin n→Ω=>(z i).2) D coin:=
   (show MeasurePreserving Prod.snd μ coin from ⟨measurable_snd,by simp only [μ,Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul]⟩).comp (eval n i)
 have smap:Measurable (fun g:Fin n→ℝ=>sample g {i} A 0):=by unfold sample;fun_prop
 have mev:MeasurableSet ev:=by
   have k:{x:Rows n 1|rule j η x a}={x|pivot j η x<a}:=Set.ext fun x=>rule_iff j x ep (by linarith) ap (by linarith)
   exact smap (k ▸ measurableSet_lt (pivot_measurable j η) measurable_const)
 have inc:(takeRows Y (Z A) {i}) ⁻¹' {x:Rows n 1|rule j η x a}⊆
    (fun z:Fin n→Ω=>(z i).2) ⁻¹' {false} ∪ G ⁻¹' ev:=by
   intro z acc
   cases b:(z i).2 with
   | false=>exact Or.inl b
   | true=>
     apply Or.inr
     have eq:takeRows Y (Z A) {i} z=sample (G z) {i} A 0:=by
       funext k j;by_cases e:k=i
       · subst k;simp [takeRows,Y,Z,G,sample,bit,b]
       · simp [takeRows,Y,Z,G,sample,bit,e]
     change rule j η _ a at acc
     change rule j η _ a
     rwa [←eq]
 have co:coin.real {false}=1/2:=by
   simp [coin,measureReal_def,PMF.toMeasure_apply_singleton,PMF.uniformOfFintype_apply]
 change D.real _≤_
 apply (measureReal_mono inc).trans ((measureReal_union_le ..).trans ?_)
 rw [sm.measureReal_preimage (measurableSet_singleton false).nullMeasurableSet,gm.measureReal_preimage mev.nullMeasurableSet,co]
 exact add_le_add_left (hh i j) _
end SelfNormalized.SignedGaussianMark
#print axioms SelfNormalized.SignedGaussianMark.one
