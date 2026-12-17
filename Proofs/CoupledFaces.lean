import DeepCoupling
import FittedBrackets
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open PositiveScalar

/-- Coupling for all half-space constraints, under the actual original (unscaled)
row coordinates when c=1. Uniform score bounds are needed only for the regularized law. -/
theorem coupled_faces {p:ℕ}[NeZero p]{J:Type*}[Fintype J](μ:Measure (EV p))[IsProbabilityMeasure μ]
    (n k:ℕ)(np:0<n)(σ c:ℝ)(sp:0<σ)(cp:0<c)(f:EV p→EV p)
    (L:ℝ≥0)(lp:0<L)(fl:LipschitzWith L f)(q:J→(EV p→L[ℝ]ℝ))(qnorm:∀j,‖q j‖≤1)(u:J→ℝ)
    (K:ℝ)(kp:0≤K)
    (regular:∀j r t, |((noised μ σ).map (fun y=>c • y)).real {z|q j (f z)≤r}-
      ((noised μ σ).map (fun y=>c • y)).real {z|q j (f z)≤t}|≤ K*|r-t|):
    |(μ.map (fun y=>c • y)).real {z|∀j,q j (f z)≤u j}-
       ((noised μ σ).map (fun y=>c • y)).real {z|∀j,q j (f z)≤u j}|≤
      (∫ z:EV p,‖z‖^k ∂gaussianVec p)/(n:ℝ)^k+
      (Fintype.card J:ℝ)*(3*K*((L:ℝ)*c*σ*(n:ℝ))):=by
  let P:=μ.prod (gaussianVec p)
  let X:=fun (j:J)(z:EV p×EV p)=>q j (f (c • z.1))
  let Y:=fun (j:J)(z:EV p×EV p)=>q j (f (c • (z.1+σ • z.2)))
  let E:={z:EV p×EV p|(n:ℝ)<‖z.2‖}
  let w:=(L:ℝ)*c*σ*(n:ℝ)
  have wp:0<w:=by dsimp [w];positivity
  have measurable(j:J):Measurable (Y j):=(q j).continuous.measurable.comp (fl.continuous.measurable.comp (by fun_prop))
  have m(j:J)(u:ℝ):MeasurableSet {z|q j (f z)≤u}:=measurableSet_le ((q j).continuous.comp fl.continuous).measurable measurable_const
  have U:MeasurableSet {z|∀j,q j (f z)≤u j}:=by
    rw [Set.setOf_forall];exact MeasurableSet.iInter (fun j=>m j (u j))
  have bad:P.real E=(gaussianVec p).real {z:EV p|(n:ℝ)<‖z‖}:=by
    have snd:MeasurePreserving Prod.snd P (gaussianVec p):=⟨measurable_snd,by simp [P]⟩
    have z:=congrArg (fun law:Measure (EV p)=>law {v|(n:ℝ)<‖v‖}) snd.map_eq
    have ms:MeasurableSet {v:EV p|(n:ℝ)<‖v‖}:=measurableSet_lt measurable_const measurable_id.norm
    change (P.map Prod.snd) _ = (gaussianVec p) _ at z
    rw [Measure.map_apply measurable_snd ms] at z
    exact congrArg ENNReal.toReal z
  have diff(z:EV p×EV p)(ok:z∉E)(j:J):|X j z-Y j z|≤w:=by
    have zn:‖z.2‖≤(n:ℝ):=le_of_not_gt ok
    have eqn: c • z.1-c • (z.1+σ • z.2)= -(c • (σ • z.2)):=by rw [smul_add];abel
    have d:=fl.dist_le_mul (c • z.1) (c • (z.1+σ • z.2))
    simp only [dist_eq_norm,eqn,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos cp,abs_of_pos sp] at d
    change |q j _-q j _|≤_
    rw [←map_sub,←Real.norm_eq_abs]
    apply ((q j).le_opNorm _).trans
    apply (mul_le_mul (qnorm j) d (norm_nonneg _) zero_le_one).trans
    dsimp only [w];rw [one_mul]
    calc (L:ℝ)*(c*(σ*‖z.2‖))≤(L:ℝ)*(c*(σ*(n:ℝ))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left zn sp.le) cp.le) L.2
         _=_:=by ring
  have reg(j:J)(r t:ℝ):|P.real {z|Y j z≤r}-P.real {z|Y j z≤t}|≤K*|r-t|:=by
    have z:=regular j r t
    rw [scaled_noisy_event μ σ c _ (m j r),scaled_noisy_event μ σ c _ (m j t)] at z
    exact z
  rw [scaled_raw_event μ c _ U,scaled_noisy_event μ σ c _ U]
  have a:=simultaneous_bracket P X Y u measurable E w K wp kp diff reg
  exact a.trans (add_le_add_right (bad.le.trans (gaussian_cut_tail p k n np)) _)
end SelfNormalized.EmpiricalOrdinary.AnyBand
