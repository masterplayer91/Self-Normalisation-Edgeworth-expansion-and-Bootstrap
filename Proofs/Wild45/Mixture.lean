import Wild45.Gap
import Wild45.Mark
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}

open Set
open scoped Classical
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
def bern (u:ℝ)(hu:u≤1):Measure Bool:=(PMF.bernoulli (ENNReal.ofReal u) (by simpa using hu)).toMeasure
instance (u:ℝ)(hu:u≤1):IsProbabilityMeasure (bern u hu):=PMF.toMeasure.isProbabilityMeasure _
theorem prob (u:ℝ)(hu:u≤1)(u0:0≤u):(bern u hu).real {true}=u:=by
 simp [bern,measureReal_def,PMF.toMeasure_apply_singleton,PMF.bernoulli_apply,ENNReal.toReal_ofReal u0]
def P (A u:ℝ)(hu:u≤1):RowLaw 1:=mixtureRows (bern u hu) μ Y (Z A) ym (zm A)

theorem projection (A r:ℝ)(r0:0≤r)(r1:r≤1):
 (P A r r1:Measure (Vec 1)).map (fun x=>x 0)=ENNReal.ofReal (1-r) • N01 + ENNReal.ofReal (r/2) • gaussianReal (-A) 1 +
    ENNReal.ofReal (r/2) • gaussianReal A 1:=by
 classical
 let m:=rowChoice Y (Z A)
 have mm:Measurable m:=Measurable.ite (measurable_fst (measurableSet_singleton true)) ((zm A).comp measurable_snd) (ym.comp measurable_snd)
 let f:Bool×Ω→ℝ:=fun z=>m z 0
 have mf:Measurable f:=(measurable_pi_apply 0).comp mm
 change (((bern r r1).prod μ).map m).map _=_
 rw [Measure.map_map (measurable_pi_apply 0) mm]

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

def Family (q:ℝ):Set (RowLaw 1):=
 {Q|∃ A r:ℝ,∃ h:r≤1, 1≤A ∧ 0≤r ∧ r≤1/2 ∧ r*A^q≤1 ∧ Q=P A r h}

def massAt (A:ℝ) (E:Set (Rows n 1)) (I:Finset (Fin n)):=fixedMass μ Y (Z A) E I

theorem expansion (r0:0≤r) (r1:r≤1) (A:ℝ) {E:Set (Rows n 1)} (me:MeasurableSet E):
  |(sample (P A r r1) n).real E - massAt A E ∅ -
      r * ∑ i:Fin n,(massAt A E {i} - massAt A E ∅)|≤ n*((n:ℝ)-1)*r^2:=by
  have e:=row_event_one_mark (bern r r1) μ Y (Z A) ym (zm A) E me
  dsimp only at e
  rw [prob _ _ r0] at e
  exact e

theorem pure (A:ℝ) {E:Set (Rows n 1)} (me:MeasurableSet E):
    (sample (P A 0 (by norm_num)) n).real E=massAt A E ∅:=by
  have e:=expansion (by norm_num: (0:ℝ)≤0) (by norm_num) A me
  simpa only [zero_mul,sub_zero,zero_pow (by decide:2≠0),mul_zero,abs_nonpos_iff,sub_eq_zero] using e

end Wild45
#print axioms Wild45.projection
#print axioms Wild45.expansion
