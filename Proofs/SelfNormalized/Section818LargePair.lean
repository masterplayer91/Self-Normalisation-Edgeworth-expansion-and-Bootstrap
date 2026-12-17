import SelfNormalized.Section818LargeTotal
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)

def ratio (x:Rows n p) (u:ℝ×Vec n) : Vec p := fun j=>
  (2*(u.1*(∑i,resample x u.2 i j)/√n))/(1+coordinateEmpiricalSquare j (resample x u.2))

theorem ratio_meas (x:Rows n p) (j:Fin p):Measurable (fun u=>ratio x u j):=by
  unfold ratio coordinateEmpiricalSquare resample;fun_prop

theorem resample_sign (o:Orient p) (x:Rows n p) (w:Vec n) (j:Fin p) (i:Fin n):
    resample (rows o x) w i j=pm (o j)*resample x w i j:=by
  simp only [resample,rows,reflect,←mul_sum];ring

theorem resample_sq (o:Orient p) (x:Rows n p) (w:Vec n) (j:Fin p):
    coordinateEmpiricalSquare j (resample (rows o x) w)=
      coordinateEmpiricalSquare j (resample x w):=by
  simp only [coordinateEmpiricalSquare,resample_sign,mul_pow,pm_sq,one_mul]

def strictMark (t r:ℝ):=if r=t then r+1 else if r= -t then r-1 else r

theorem sign_mark {t:ℝ} (tp:0<t) (r:ℝ) (d:Bool):
    t<pm d*strictMark t r ↔ t≤pm d*r:=by
  unfold strictMark
  cases d <;> simp only [pm,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] <;>
    split_ifs <;> constructor <;> intro h <;> linarith +splitNe

theorem abs_mark {t:ℝ} (_tp:0<t) (r:ℝ):
    |strictMark t r|≤t ↔ |r|<t:=by
  rw [abs_le,abs_lt]
  unfold strictMark
  split_ifs <;> constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith +splitNe

def marked (x:Rows n p) (t:ℝ) (u:ℝ×Vec n):Vec p:=fun j=>strictMark t (ratio x u j)
theorem marked_meas (x:Rows n p) (t:ℝ) (j:Fin p): Measurable (fun u=>marked x t u j):=by
  have h:=ratio_meas x j
  unfold marked strictMark
  exact Measurable.ite (measurableSet_eq_fun h measurable_const) (h.add_const _)
    (Measurable.ite (measurableSet_eq_fun h measurable_const) (h.sub_const _) h)

theorem ratio_orthant (ν:ProbabilityMeasure ℝ) (x:Rows n p)
    (J:Finset (Fin p)) (o:Orient p) {t:ℝ} (tp:0<t):
    (fitProb ν n).real (exceed (reflect o ∘ marked x t) J t)=
      fitRawOrthant ν (coreIndex J) (rows o x) t (flatCut t):=by
  unfold fitRawOrthant
  congr 1
  ext z
  change (∀j∈J,t<reflect o (marked x t z) j) ↔ ∀i,t≤fitTrial (coreIndex J) (rows o x) t z i
  rw [←all_coreIndices J (fun j=>t<reflect o (marked x t z) j)]
  apply forall_congr'
  intro i
  let j:=coreIndex J i
  have gp:0<1+coordinateEmpiricalSquare j (resample x z.2):=by
    unfold coordinateEmpiricalSquare;positivity
  change t<pm (o j)*strictMark t ((2*(z.1*(∑i,resample x z.2 i j)/√n))/
      (1+coordinateEmpiricalSquare j (resample x z.2))) ↔ _
  rw [sign_mark tp,←mul_div_assoc,le_div_iff₀ gp]
  simp only [fitTrial,resample_sign,resample_sq,←mul_sum]
  unfold j
  simp only [div_eq_mul_inv]
  constructor <;> intro h <;> linarith! only [h]

def rawLevel (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ) (J:Finset (Fin p)) :=
   avg (fun o:Orient p=>(2:ℝ)^J.card*fitRawOrthant ν (coreIndex J) (rows o x) t (flatCut t))

theorem ratio_average (ν:ProbabilityMeasure ℝ) (x:Rows n p) (J:Finset (Fin p))
    {t:ℝ} (tn:0<t) :
    (fitProb ν n).real (exceed (modulus (marked x t)) J t)=rawLevel ν x t J:=by
  rw [all_signs (fitProb ν n) (marked x t) (marked_meas x t) J tn.le]
  simp_rw [fun o=>ratio_orthant ν x J o tn]
  rfl

def tangentCDF (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) (t:ℝ) :=
  (sample ν n).real {w | ∀j∈keepColumns b x,
    |2*((∑i,resample x w i j)/√n)/(1+coordinateEmpiricalSquare j (resample x w))| < t}

theorem tangent_identity_cdf (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) {t:ℝ} (tp:0<t):
    maskCDF (fitProb ν n) (keepColumns b x) (modulus (marked x t)) t=tangentCDF ν b x t:=by
  let S:=keepColumns b x
  let E: Set (ℝ × Vec n):={z|∀j∈S,|ratio x z j|<t}
  have me:MeasurableSet E:=by
    unfold E;simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>
      measurableSet_lt (ratio_meas x j).abs measurable_const
  have eq (s:ℝ) (one:|s|=1) : (fitSignLaw ν n s).real E=tangentCDF ν b x t:=by
    rw [fitSignLaw,map_measureReal_apply (by fun_prop) me]
    unfold tangentCDF
    congr 1
    ext w
    change (∀j∈S,|ratio x (s,w) j|<t) ↔ _
    simp only [ratio,Set.mem_setOf_eq,abs_div,abs_mul,one,one_mul,S]
  have eqe : maskCDF (fitProb ν n) S (modulus (marked x t)) t=(fitProb ν n).real E:=by
    unfold maskCDF
    congr 1
    ext z
    simp only [E,Set.mem_setOf_eq,modulus,marked,abs_mark tp]
  rw [eqe]
  rw [fitProb,fitPair,Measure.real,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change 2⁻¹*((fitSignLaw ν n 1).real E+(fitSignLaw ν n (-1)).real E)=_
  rw [eq 1 (by norm_num),eq (-1) (by norm_num)]
  ring

end OrdinaryWildThreeHalves.EvenFit
end
