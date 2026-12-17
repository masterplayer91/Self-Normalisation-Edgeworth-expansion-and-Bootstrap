import SelfNormalized.Section838FouDamping
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
open Section811

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}

theorem tilted_projection {A:Rows n k} {I:Finset (Fin n)} {T:ℝ}
    (wt:weightClass ν B) (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    (g:Geometry A I B T (κ/8)) (tp:0<T) (y:Vec k)
    (R:Fin n→ℝ→ℝ) (rm:∀i,Measurable (R i)) (rs:∀i w,|w|≤B→|R i w|≤3)
    (d:ℝ) (b l:Vec n) (Z:Vec n→ℝ)
    (e:∀w,Z w=d+∑i,cubicPhase (project A y i) (b i) (l i) (w i)) :
    ‖∫w,(exp (∑i,R i (w i)):ℂ)*Complex.exp ((Z w:ℂ)*Complex.I) ∂sample ν n‖ ≤
      (∫w,exp (∑i,R i (w i)) ∂sample ν n)*
        exp (-(fitDecay (exp (-2)*c) κ)*min (energy y) (T^2)):=by
  let ms:∀_:Fin n,MeasureSpace ℝ:=fun _=>⟨(ν:Measure ℝ)⟩
  let sf:∀i,@SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume:=
    fun _=>inferInstanceAs (SigmaFinite (ν:Measure ℝ))
  let f:=fun i w=>(exp (R i w):ℂ)*Complex.exp ((cubicPhase (project A y i) (b i) (l i) w:ℂ)*Complex.I)
  have ef(w:Vec n):(exp (∑i,R i (w i)):ℂ)*Complex.exp ((Z w:ℂ)*Complex.I)=
      Complex.exp ((d:ℂ)*Complex.I)*∏i,f i (w i):=by
    rw [e,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_sum,
      Finset.sum_mul,Complex.exp_sum,Real.exp_sum,Complex.ofReal_prod,mul_left_comm]
    simp only [f,prod_mul_distrib]
  have fprod : (∫w,∏i,f i (w i) ∂sample ν n)=∏i,∫u,f i u ∂(ν:Measure ℝ):=
    @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>ℝ) f ms sf
  have rprod : (∫w,∏i,exp (R i (w i)) ∂sample ν n)=∏i,∫u,exp (R i u) ∂(ν:Measure ℝ):=
    @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>ℝ) (fun i w=>exp (R i w)) ms sf
  simp_rw [ef]
  rw [integral_const_mul,fprod,
    norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_prod]
  simp_rw [Real.exp_sum]
  rw [rprod]
  have m:0≤∏i,∫w,exp (R i w) ∂(ν:Measure ℝ):=
    prod_nonneg fun _ _=>integral_nonneg fun _=>exp_nonneg _
  refine (prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>damp3 wt gap
    (project A y i) (b i) (l i) (R i) (rm i) (rs i))).trans ?_
  rw [prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) m
  have d0:decay (exp (-2)*c)≤exp (-6)*c:=by
    refine (min_le_right ..).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add];norm_num
  have ec:=energy_cap g tp y
  have cp0:0≤exp (-6)*c:=by positivity
  have kp0:0≤κ/8:=by positivity
  have ep:0≤min (energy y) (T^2):=le_min (sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _)
  rw [neg_mul,neg_mul,neg_le_neg_iff,fitDecay,mul_assoc]
  exact (mul_le_mul_of_nonneg_right d0 (mul_nonneg kp0 ep)).trans
    (mul_le_mul_of_nonneg_left ec cp0)

end EvenFit.One.Refit
end OrdinaryWildThreeHalves
