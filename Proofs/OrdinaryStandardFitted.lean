import LinearizedFaceCovariance
import EmpiricalUnits
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalMoments EmpiricalRankEvents EmpiricalTube EmpiricalTwoBands EmpiricalProbability

/-- The true empirical parent distribution after positive marginal standardization. -/
def standardizedFitted {n p:ℕ}[NeZero n](x:Rows n p)(d:Vec p):RowLaw p:=
  ⟨(indexLaw n).map (fun k=>units d (centered x k)),isProbabilityMeasure_map (measurable_of_finite _).aemeasurable⟩

def inSample {n p:ℕ}(x:Rows n p)(i j:Fin p):ℝ:=(n:ℝ)⁻¹*∑k,centered x k i*centered x k j
def varianceScale {n p:ℕ}(x:Rows n p)(i:Fin p):ℝ:=(sqrt (inSample x i i))⁻¹

theorem standardizedFitted_int {n p:ℕ}[NeZero n](x:Rows n p)(d:Vec p)(f:Vec p→ℝ)(mf:Measurable f):
    (∫y,f y ∂(standardizedFitted x d:Measure (Vec p)))=
    (n:ℝ)⁻¹*∑k,f (units d (centered x k)):=by
  change (∫y,f y ∂(indexLaw n).map (fun k=>units d (centered x k)))=_
  rw [integral_map (measurable_of_finite _).aemeasurable mf.aestronglyMeasurable]
  unfold indexLaw;rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,Finset.mul_sum]

theorem fitted_correlation {n p:ℕ}[NeZero n](x:Rows n p)(d:Vec p)(i j:Fin p):
    correl (standardizedFitted x d) i j=d i*d j*inSample x i j:=by
  unfold correl;rw [standardizedFitted_int x d _ (by fun_prop)]
  dsimp only [units,inSample]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _;ring

theorem standardizedFitted_std {n p:ℕ}[NeZero n](x:Rows n p)(vp:∀i,0 < inSample x i i):
    standardRows (standardizedFitted x (varianceScale x)):=by
  have np:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  intro i;constructor
  · rw [standardizedFitted_int x _ _ (measurable_pi_apply i)]
    dsimp only [units,centered];rw [←Finset.mul_sum,Finset.sum_sub_distrib];simp [np];right;field_simp
  · rw [fitted_correlation];dsimp only [varianceScale]
    have s:=sq_sqrt (vp i).le;have sp:=sqrt_pos.mpr (vp i);field_simp;linarith

theorem standardFitted_moment {n p:ℕ}[NeZero n](x:Rows n p)(d:Vec p){B:ℝ}
    (Bp:0≤B)(upper:∀i,|d i|≤B):
    momentBound (standardizedFitted x d) 3 (8*B^3*((n:ℝ)⁻¹*∑i,‖x i‖^3)):=by
  let law:=(standardizedFitted x d:Measure (Vec p))
  let pwr(j:Fin p)(y:Vec p):=|y j|^3
  have me(j):Measurable (pwr j):=by dsimp [pwr];fun_prop
  have ident(k:Fin n):centered x k=x k-fittedMean x:=by
    ext j;dsimp [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
  intro j
  have eqr(y:Vec p):|y j|^(3:ℝ)=pwr j y:=Real.rpow_natCast _ 3
  simp_rw [eqr]
  constructor
  · change Integrable (pwr j) ((indexLaw n).map (fun k=>units d (centered x k)))
    apply (integrable_map_measure (me j).aestronglyMeasurable (measurable_of_finite _).aemeasurable).2
    exact Integrable.of_finite
  · rw [standardizedFitted_int x d (pwr j) (me j)]
    have ri(k:Fin n):pwr j (units d (centered x k))≤B^3*‖x k-fittedMean x‖^3:=by
      dsimp only [pwr,units];rw [abs_mul,mul_pow,ident]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (upper j) 3)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_coord _ _) 3) (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _=>ri k)) (by positivity:(0:ℝ)≤(n:ℝ)⁻¹)).trans
    rw [←Finset.mul_sum,show (n:ℝ)⁻¹*(B^3*∑ k,‖x k-fittedMean x‖^3)=B^3*empiricalMoment 3 x by dsimp [empiricalMoment];ring]
    have be:=empiricalMoment_le (NeZero.pos n) 3 x;norm_num at be
    exact (mul_le_mul_of_nonneg_left be (pow_nonneg Bp 3)).trans_eq (by ring)

/-- Exact positive rescaling of the full conditional law, simultaneously at
every threshold. The maximum and all ties are preserved coordinatewise. -/
theorem standardizedFitted_cdf {n p:ℕ}[NeZero n][NeZero p](x:Rows n p)(d:Vec p)(dp:∀j,0<d j)
    (t:ℝ):empirical x {y|maximum .upper y≤t}=
      (Measure.pi (fun _:Fin n=>(standardizedFitted x d:Measure (Vec p)))).real {y|maximum .upper y≤t}:=by
  let K:=fun k:Fin n=>units d (centered x k)
  let data:=fun i:Fin n→Fin n=>fun k=>K (i k)
  let ms:=measurableSet_le (EmpiricalRankEvents.maximum_measurable (n:=n) (p:=p) .upper) (measurable_const (a:=t))
  let ν:=Measure.pi (fun _:Fin n=>(standardizedFitted x d:Measure (Vec p)))
  have mp:MeasurePreserving data (resamplingLaw n) ν:=by
    rw [←label_product];exact measurePreserving_pi _ _ (f:=fun _:Fin n=>K) (fun _=>⟨measurable_of_finite _,rfl⟩)
  have maximumK(i:Fin n→Fin n):maximum .upper (data i)=maximum .upper (selected x i):=by
    have cn(j):columnNorm (data i) j=d j*columnNorm (selected x i) j:=by
      dsimp [data,K,units,selected,columnNorm];simp_rw [mul_pow];rw [←Finset.mul_sum,sqrt_mul (sq_nonneg _),sqrt_sq (dp j).le]
    have cmp(j):component (data i) j=component (selected x i) j:=by
      dsimp only [component];rw [cn]
      change (∑k,d j*centered x (i k) j)/(d j*columnNorm (selected x i) j)=_
      rw [←Finset.mul_sum];change (d j*(∑k,centered x (i k) j))/(d j*columnNorm (selected x i) j)=(∑k,centered x (i k) j)/columnNorm (selected x i) j;exact mul_div_mul_left _ _ (dp j).ne'
    unfold maximum;congr 1;funext j;rw [cmp]
  have ev:data ⁻¹' {y|maximum .upper y≤t}=(selected x) ⁻¹' {y|maximum .upper y≤t}:=by
    ext i;change maximum .upper (data i)≤t ↔ _;rw [maximumK];rfl
  have c:((resamplingLaw n).real ((selected x) ⁻¹' {y|maximum .upper y≤t}))=empirical x {y|maximum .upper y≤t}:=by
    rw [←integral_indicator_one (ms.preimage (measurable_of_finite _)),Occupancy.integral_resampling_eq_avg]
    unfold empirical Occupancy.avg;simp only [Fintype.card_fun,Fintype.card_fin,Pi.one_apply,Nat.cast_pow];rfl
  rw [←c,←ev];exact congrArg ENNReal.toReal (mp.measure_preimage ms.nullMeasurableSet)
end SelfNormalized.OrdinaryCLT
