import ShapeDecay
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Real Set Filter
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E S F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem decay_integrable (μ:Measure E) [μ.IsAddHaarMeasure] (k:ℕ)
    (kd:Module.finrank ℝ E<k)(y:E):Integrable (fun z=>decay k (z-y)) μ:=by
  have I:=integrable_one_add_norm (μ:=μ) (r:=(k:ℝ)) (by exact_mod_cast kd)
  have e: (fun z:E=>(1+‖z‖)^(-(k:ℝ)))=decay k:=by
    funext z;rw [Real.rpow_neg (by positivity),Real.rpow_natCast];rfl
  rw [e] at I
  exact I.comp_sub_right y

theorem weighted_integral_bound (μ:Measure E) [μ.IsAddHaarMeasure] (B:Set E)
    (k:ℕ)(kd:Module.finrank ℝ E<k)(y:E)(C:ℝ)(C0:0≤C)(q:E→F)
    (major:∀z,‖q z‖≤C*decay k (z-y)):
    ‖∫z in B,q z ∂μ‖≤C*∫z,decay k z ∂μ:=by
  have i:=decay_integrable μ k kd y
  apply (norm_integral_le_of_norm_le (i.integrableOn.const_mul C) (ae_of_all _ major)).trans
  have lim:=integral_mono_measure (Measure.restrict_le_self (μ:=μ) (s:=B))
    (ae_of_all _ fun z=>mul_nonneg C0 (decay_pos k (z-y)).le) (i.const_mul C)
  apply lim.trans_eq
  rw [integral_const_mul,integral_sub_right_eq_self]

/-- Differentiation of the actual integral of the pulled-back face density
on a fixed region. The nearby spatial majorant and the uniform derivative
bound are consequences of a translated, weighted pointwise estimate. -/
theorem weighted_integral_step (μ:Measure E) [μ.IsAddHaarMeasure] (B:Set E)
    (k:ℕ)(kd:Module.finrank ℝ E<k)(T:S→E)(tl:LipschitzWith 1 T)
    (q:S→E→F)(R:S→E→(S→L[ℝ]F))(qm:∀s,AEStronglyMeasurable (q s) (μ.restrict B))
    (rm:∀s,AEStronglyMeasurable (R s) (μ.restrict B))
    (dif:∀s z,HasFDerivAt (fun t=>q t z) (R s z) s)
    (C:ℝ)(qbd:∀s z,‖q s z‖≤C*decay k (z-T s))(rbd:∀s z,‖R s z‖≤C*decay k (z-T s))
    (C0:0≤C)(s:S):
    HasFDerivAt (fun t=>∫z in B,q t z ∂μ) (∫z in B,R s z ∂μ) s ∧
      ‖∫z in B,R s z ∂μ‖≤C*∫z,decay k z ∂μ:=by
  refine ⟨?_,weighted_integral_bound μ B k kd (T s) C C0 (R s) (rbd s)⟩
  let H:=fun z:E=> (C*(1+1)^k)*decay k (z-T s)
  have i:=decay_integrable μ k kd (T s)
  have qI:Integrable (q s) (μ.restrict B):=(i.integrableOn.const_mul C).mono' (qm s) (ae_of_all _ (qbd s))
  have hi: Integrable H (μ.restrict B):=i.integrableOn.const_mul _
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (by norm_num:(0:ℝ)<1)
      (Eventually.of_forall qm) qI (rm s) _ hi (ae_of_all _ fun z t _=>dif t z)
  apply ae_of_all;intro z t ht
  have delta:‖T s-T t‖≤1:=by
    rw [norm_sub_rev]
    have v:=lipschitzWith_iff_norm_sub_le.mp tl t s
    simp only [NNReal.coe_one,one_mul] at v
    exact v.trans (le_of_lt (show ‖t-s‖<1 by simpa [Metric.mem_ball,dist_eq_norm] using ht))
  have shift:‖(z-T s)-(z-T t)‖≤1:=by
    rw [show (z-T s)-(z-T t)=T t-T s by abel,norm_sub_rev];exact delta
  have ds:=decay_displace (m:=k) (z-T t) (z-T s) 1 (by norm_num) shift
  apply (rbd t z).trans
  exact (mul_le_mul_of_nonneg_left ds C0).trans_eq (by dsimp [H];ring)
end SelfNormalized.ShapeInverse
