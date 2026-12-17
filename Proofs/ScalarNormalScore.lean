import ScalarTailInversion
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Complex
open scoped BigOperators NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open GaussianSymbols ScalarEdgeworth CriticalProducts
set_option maxHeartbeats 950000

theorem score_sq (β x:ℝ) :
    Integrable (fun y=>(tangentScore β x y)^2) normal ∧
    (∫y,(tangentScore β x y)^2 ∂normal)≤3*(1+β^2/6+β^2*x^2/2):=by
  let W:=fun (k:ℕ) y=>(wick k y)^2
  have int (k:ℕ):Integrable (W k) normal:=Integrable.of_integral_ne_zero (by
    have v:=wick_orthogonal k k
    simp only [if_true] at v
    change (∫y,(wick k y)^2 ∂normal)≠0
    simp_rw [sq];rw [v];exact_mod_cast (Nat.factorial_ne_zero k))
  have ev(k:ℕ):(∫y,W k y ∂normal)=(k.factorial:ℝ):=by simpa only [W,sq,if_true] using wick_orthogonal k k
  let R:=fun y=>3*(1+β^2/36*W 3 y+β^2*x^2/4*W 2 y)
  have oi:Integrable (fun y=>1+β^2/36*W 3 y) normal:= (integrable_const (μ:=normal) (1:ℝ)).add ((int 3).const_mul (β^2/36))
  have ri:Integrable R normal:=(oi.add ((int 2).const_mul (β^2*x^2/4))).const_mul 3
  have bound(y:ℝ):(tangentScore β x y)^2≤R y:=by
    let A:=β/6*wick 3 y
    let B:= -(β*x/2)*wick 2 y
    have g:tangentScore β x y=1+A+B:=by simp [tangentScore,A,B,wick];ring
    have w:R y=3*(1+A^2+B^2):=by dsimp [R,A,B,W];ring
    rw [g,w];nlinarith only [sq_nonneg (1-A),sq_nonneg (1-B),sq_nonneg (A-B)]
  have gi:Integrable (fun y=>(tangentScore β x y)^2) normal:=ri.mono' (by apply Continuous.aestronglyMeasurable;unfold tangentScore;fun_prop)
    (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact bound y))
  refine ⟨gi,(integral_mono gi ri bound).trans_eq ?_⟩
  dsimp only [R]
  rw [integral_const_mul,integral_add oi ((int 2).const_mul (β^2*x^2/4)),integral_add (integrable_const (μ:=normal) (1:ℝ)) ((int 3).const_mul (β^2/36)),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,integral_const_mul,ev,ev]
  norm_num [Nat.factorial];ring

theorem score_lp (β x:ℝ):MemLp (tangentScore β x) 2 normal:=
    (memLp_two_iff_integrable_sq (by apply Continuous.aestronglyMeasurable;unfold tangentScore;fun_prop)).mpr (score_sq ..).1

theorem score_tilt_I (β x a:ℝ) (ap:0<a):Integrable (fun y=>tangentScore β x y*Real.exp (a*y)) normal:=by
  have nz:(a:ℂ)≠0:=by exact_mod_cast ap.ne'
  let f:=fun k y=>wick k y*Real.exp (a*y)
  have fi(k:ℕ):Integrable (f k) normal:=by
    apply (tilted_wick_integrable k nz).re.congr
    filter_upwards with y
    simp [f,←Complex.ofReal_mul,←Complex.ofReal_exp]
  apply ((fi 0).add ((((fi 3).div_const 6).sub (((fi 2).const_mul x).div_const 2)).const_mul β)).congr
  filter_upwards with y;dsimp [tangentScore,f,wick];ring

theorem score_Gtail (β x:ℝ) (weak:Bool):
    (∫y in (if weak then Ici x else Ioi x),tangentScore β x y ∂normal)=
     survival normal x-β*(1+2*x^2)*ScalarEdgeworth.density x/6:=by
  have zero:normal {x}=0:=gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero (measure_singleton _)
  have hg: (normal:Measure ℝ).restrict (Ici x)=(normal:Measure ℝ).restrict (Ioi x):=by
    apply Measure.restrict_congr_set
    filter_upwards [compl_mem_ae_iff.mpr zero] with y hy
    apply propext
    exact ⟨fun h=>(h.lt_or_eq).resolve_right (fun e=>hy (by simpa using e.symm)),le_of_lt⟩
  have strict (s:Bool):(normal:Measure ℝ).restrict (if s then Ici x else Ioi x)=(normal:Measure ℝ).restrict (Ioi x):=by cases s <;> simp [hg]
  rw [strict weak,←integral_indicator measurableSet_Ioi,integral_gaussianReal_eq_integral_smul (v:=1) (by norm_num)]
  have eq(y:ℝ):gaussianPDFReal 0 1 y • (Ioi x).indicator (tangentScore β x) y =
      (Ioi x).indicator (fun z=>tangentScore β x z*ScalarEdgeworth.density z) y:=by
    by_cases h:y∈Ioi x <;>simp [h,ScalarEdgeworth.density,mul_comm]
  simp_rw [eq];rw [integral_indicator measurableSet_Ioi];exact score_tail x β
end SelfNormalized.ScalarTangent
