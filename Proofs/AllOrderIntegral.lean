import ImageLiftSmooth
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Real Set Finset Filter
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
universe u
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
variable {S:Type u} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem continuous_weighted {F:Type*} [NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]
    (μ:Measure E)[μ.IsAddHaarMeasure](B:Set E)(k:ℕ)(kd:Module.finrank ℝ E<k)
    (T:S→E)(tl:LipschitzWith 1 T)(q:E×S→F)(qd:Continuous q)
    (C:ℝ)(C0:0≤C)(bound:∀ z s,‖q (z,s)‖≤C*decay k (z-T s)):
    Continuous (fun s=>∫z in B,q (z,s) ∂μ):=by
  apply continuous_iff_continuousAt.mpr;intro s
  let H:=fun z:E=>(C*2^k)*decay k (z-T s)
  have ih:Integrable H (μ.restrict B):=(decay_integrable μ k kd (T s)).integrableOn.const_mul _
  apply tendsto_integral_filter_of_dominated_convergence H (Eventually.of_forall (fun t=>
    (qd.comp (continuous_id.prodMk (continuous_const (y:=t)))).aestronglyMeasurable)) _ ih
    (ae_of_all _ fun z=>(qd.comp (continuous_const.prodMk continuous_id)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds s (by norm_num : (0:ℝ)<1)] with t ht
  apply ae_of_all;intro z
  have v:=lipschitzWith_iff_norm_sub_le.mp tl t s
  simp only [NNReal.coe_one,one_mul] at v
  have d:‖(z-T s)-(z-T t)‖≤1:=by
    rw [show (z-T s)-(z-T t)=T t-T s by abel]
    exact v.trans (le_of_lt (show ‖t-s‖<1 by simpa [Metric.mem_ball,dist_eq_norm] using ht))
  apply (bound z t).trans
  have c:=mul_le_mul_of_nonneg_left (decay_displace (m:=k) (z-T t) (z-T s) 1 (by norm_num) d) C0
  simpa only [H,one_add_one_eq_two,←mul_assoc] using c

/-- Arbitrary finite order of the integral, with uniform bounds for all
orders through r, from the actual differentiated integrand bounds. The
induction is simultaneous in the target Banach space. -/
theorem all_order_integral (μ:Measure E)[μ.IsAddHaarMeasure](B:Set E)(k:ℕ)
    (kd:Module.finrank ℝ E<k)(T:S→E)(tl:LipschitzWith 1 T)(C:ℝ)(C0:0≤C)(r:ℕ):
    ∀{F:Type u}[NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]
    (q:E×S→F),ContDiff ℝ r q →
    (∀z s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j (fun t=>q (z,t)) s‖≤C*decay k (z-T s)) →
    let H:=fun s=>∫z in B,q (z,s) ∂μ
    ContDiff ℝ r H ∧ ∀s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j H s‖≤ C*∫z,decay k z ∂μ:=by
  induction r with
  | zero=>
    intro F _ _ _ q qC all H
    have bd(z:E)(s:S):‖q (z,s)‖≤C*decay k (z-T s):=by simpa only [norm_iteratedFDeriv_zero] using all z s 0 (by decide)
    refine ⟨contDiff_zero.mpr (continuous_weighted μ B k kd T tl q qC.continuous C C0 bd),?_⟩
    intro s j j0;have :=Nat.eq_zero_of_le_zero j0;subst j
    simpa only [norm_iteratedFDeriv_zero,H] using weighted_integral_bound μ B k kd (T s) C C0 _ (fun z=>bd z s)
  | succ r ih=>
    intro F _ _ _ q qC all H
    let R:=partialMap q
    have rC:ContDiff ℝ r R:=partial_smooth q qC
    have br(z:E)(s:S)(j:ℕ)(jr:j≤r):‖iteratedFDeriv ℝ j (fun t=>R (z,t)) s‖≤C*decay k (z-T s):=by
      change ‖iteratedFDeriv ℝ j (fderiv ℝ (fun t=>q (z,t))) s‖≤_
      rw [norm_iteratedFDeriv_fderiv];exact all z s (j+1) (Nat.succ_le_succ jr)
    obtain ⟨Cr,bdr⟩:=ih R rC br
    let Q:=fun s=>∫z in B,R (z,s) ∂μ
    have b0(s:S)(z:E):‖q (z,s)‖≤C*decay k (z-T s):=by simpa only [norm_iteratedFDeriv_zero] using all z s 0 (Nat.zero_le _)
    have b1(s:S)(z:E):‖R (z,s)‖≤C*decay k (z-T s):=by simpa only [norm_iteratedFDeriv_zero] using br z s 0 (Nat.zero_le _)
    have dr(s:S)(z:E):HasFDerivAt (fun t=>q (z,t)) (R (z,s)) s:=(qC.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s |>.hasFDerivAt
    have ds(s:S):HasFDerivAt H (Q s) s:=(weighted_integral_step μ B k kd T tl (fun s z=>q (z,s)) (fun s z=>R (z,s))
       (fun s=>(qC.continuous.comp (continuous_id.prodMk (continuous_const (y:=s)))).aestronglyMeasurable)
       (fun s=>(rC.continuous.comp (continuous_id.prodMk (continuous_const (y:=s)))).aestronglyMeasurable)
       dr C b0 b1 C0 s).1
    refine ⟨(contDiff_succ_iff_hasFDerivAt (n:=r)).mpr ⟨Q,Cr,ds⟩,?_⟩
    intro s j jl
    cases j with
    | zero=> simpa only [H,norm_iteratedFDeriv_zero] using weighted_integral_bound μ B k kd (T s) C C0 _ (b0 s)
    | succ j=>
      have eqn:fderiv ℝ H=Q:=funext fun t=>(ds t).fderiv
      rw [←norm_iteratedFDeriv_fderiv,eqn]
      exact bdr s j (Nat.le_of_succ_le_succ jl)
end SelfNormalized.ShapeInverse
