import EmpiricalMixtureLower
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalScalarIdentity
open Specification Experiments EmpiricalContamination SignedGaussianMark EmpiricalMixtureLower Occupancy
theorem projection (A r:ℝ)(r0:0≤r)(r1:r≤1):
 (P A r r1:Measure (Vec 1)).map (fun x=>x 0)=SharpArbitraryMarks.component r A 1:=by
 classical
 let m:=rowChoice Y (Z A)
 have mm:Measurable m:=Measurable.ite (measurable_fst (measurableSet_singleton true)) ((zm A).comp measurable_snd) (ym.comp measurable_snd)
 let f:Bool×Ω→ℝ:=fun z=>m z 0
 have mf:Measurable f:=(measurable_pi_apply 0).comp mm
 have v:ArbitraryDensity.stdVar 1=1:=by ext;norm_num [ArbitraryDensity.stdVar]
 change (((bern r r1).prod μ).map m).map _=_
 rw [Measure.map_map (measurable_pi_apply 0) mm,ArbitraryDensity.scalar_mixture,v]
 simp only [div_one]
 ext1 S hS
 change (((bern r r1).prod μ).map f) S=_
 rw [Measure.map_apply mf hS,Measure.prod_apply (mf hS),lintegral_fintype,Fintype.sum_bool]
 have mass (b:Bool): (bern r r1) {b}=if b then ENNReal.ofReal r else ENNReal.ofReal (1-r):=by
   cases b <;> simp [bern,PMF.toMeasure_apply_singleton,PMF.bernoulli_apply,ENNReal.ofReal_sub 1 r0]
 have clean: μ (Prod.mk false ⁻¹' (f ⁻¹' S))=N01 S:=by
   change (N01.prod coin) (Prod.fst ⁻¹' S)=_
   rw [←Measure.map_apply measurable_fst hS,Measure.map_fst_prod];simp only [measure_univ,one_smul]
 have mark: μ (Prod.mk true ⁻¹' (f ⁻¹' S))=
    ENNReal.ofReal (1/2:ℝ)*gaussianReal (-A) 1 S + ENNReal.ofReal (1/2:ℝ)*gaussianReal A 1 S:=by
   change (N01.prod coin) _=_
   rw [Measure.prod_apply_symm ((show Measurable (Prod.mk true : Ω→Bool×Ω) by fun_prop) (mf hS)),lintegral_fintype,Fintype.sum_bool]
   have each (b:Bool):coin {b}=ENNReal.ofReal (1/2:ℝ):=by
     cases b <;> norm_num [coin,PMF.toMeasure_apply_singleton,PMF.uniformOfFintype_apply,ENNReal.ofReal_div_of_pos]
   have tr (a:ℝ): N01 ((fun x:ℝ=>x+a) ⁻¹' S)=gaussianReal a 1 S:=by
     rw [←Measure.map_apply (by fun_prop: Measurable (fun x:ℝ=>x+a)) hS];change ((gaussianReal 0 1).map _) S=_;rw [gaussianReal_map_add_const,zero_add]
   change _ * coin {true} + _ * coin {false}=_
   rw [each,each]
   change N01 ((fun x:ℝ=>x+A) ⁻¹' S)*_+N01 ((fun x:ℝ=>x+(-A)) ⁻¹' S)*_=_
   rw [tr,tr];simp only [mul_comm,add_comm]
 rw [clean,mark,mass,mass]
 have frac:ENNReal.ofReal (r/2)=ENNReal.ofReal r*ENNReal.ofReal (1/2:ℝ):=by rw [←ENNReal.ofReal_mul r0];congr 1;ring
 simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false,Measure.add_apply,Measure.smul_apply,smul_eq_mul,frac,add_mul]
 change _= _ * N01 S + _ + _
 simp only [mul_assoc,mul_comm,mul_left_comm,add_assoc,add_comm,add_left_comm]
end SelfNormalized.EmpiricalScalarIdentity
#print axioms SelfNormalized.EmpiricalScalarIdentity.projection
