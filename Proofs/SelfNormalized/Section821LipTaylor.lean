import SelfNormalized.Section821LipCurve
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

theorem central_cube_taylor (kp:0<κ) (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃K:ℝ,0<K ∧ ∀(p:ℕ)[NeZero p]
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀ (s t:ℝ),curve A s∈Icc η (1-η) → curve A t∈Icc η (1-η) →
      |curve A t-curve A s-cubeDerivative P A s*(t-s)| ≤ K*(√(logSize 1 p)*|t-s|)^2:=by
  let b:=η/2
  have bp:0<b:=by unfold b;positivity
  have bu:b<1/2:=by unfold b;linarith
  let V:=windowCap κ b
  let C:=sumBudget U b (exp (fitShift κ U)) * (radialConst κ U * (V+2)^2)
  have vp:0<V:=zero_lt_one.trans_le (windowCap_one ..)
  have cp:0<C:=mul_pos (exp_pos _) (mul_pos (radial_const_pos kp U) (by positivity))
  refine ⟨C,cp,?_⟩
  intro p _ P A data fac
  let r:=factorRadius A b
  let B:=(V+2)*√(logSize 1 p)
  have h1:1≤√(logSize 1 p):=one_le_sqrt.mpr (logSize_ge_one 1 p)
  have hb:2≤B:=by unfold B;nlinarith only [vp,h1]
  have hit:curve A r=b:=reference_level P A (gaussian_class_from_data P data).1 fac bp
    ⟨le_rfl,by linarith⟩
  have cent:curve A r∈Icc b (1-b):=by rw [hit];exact ⟨le_rfl,by linarith⟩
  have width(t:ℝ) (tc:curve A t∈Icc b (1-b)):|t|+2≤B:=by
    have ht:= (window_bound (n:=1) data fac kp bp bu (t:=t)
      ⟨by linarith only [tc.1,bp],by linarith only [tc.2,bp]⟩).2.1
    unfold B V;linarith only [h1,ht]
  have hr:1+|r|≤B:=by linarith only [width r cent]
  have central(t:ℝ) (tc:curve A t∈Icc η (1-η)):r≤t ∧ |t|+2≤B:=by
    have lt:b<curve A t:=by unfold b;linarith only [tc.1,ep]
    exact ⟨le_of_not_gt fun bad=>not_le.mpr lt ((curve_mono A bad.le).trans_eq hit),
      width t ⟨lt.le,by unfold b;linarith only [tc.2,ep]⟩⟩
  intro s t sc tc
  obtain ⟨rs,hs⟩:=central s sc
  obtain ⟨rt,ht⟩:=central t tc
  refine (cube_taylor data kp up A fac bp cent hb hr hs ht rs rt).trans_eq ?_
  rw [mul_pow _ |t-s|,sq_abs]
  unfold B C;ring

/-- The inverse modulus turns a small, fixed increment in probability
into a lower bound for the linear coefficient of the cube expansion. -/
theorem secant_lower [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {C K Q:ℝ} (cp:0<C) (kp:0<K) (ep:0<η)
    (sc:curve A s∈Icc η (1-η))
    (iv:∀t:ℝ,s≤t→curve A t∈Icc (η/2) (1-η/2) →
      √(1+log p)*(t-s)≤C*(curve A t-curve A s))
    (tay:∀t:ℝ,curve A t∈Icc (η/2) (1-η/2) →
      |curve A t-curve A s-Q*(t-s)|≤K*(√(logSize 1 p)*|t-s|)^2):
    1/(2*C)*√(logSize 1 p)≤Q:=by
  let ε:=min (η/2) (1/(2*K*C^2))
  have e0:0<ε:=by unfold ε;positivity
  have e1:ε≤η/2:=min_le_left ..
  let t:=factorRadius A (curve A s+ε)
  have hit:curve A t=curve A s+ε:=reference_level P A (gaussian_class_from_data P data).1
    fac (half_pos ep) ⟨by linarith only [sc.1,ep,e0],by linarith only [sc.2,e1]⟩
  have tc:curve A t∈Icc (η/2) (1-η/2):=by
    rw [hit];exact ⟨by linarith only [sc.1,ep,e0],by linarith only [sc.2,e1]⟩
  have st:s<t:=lt_of_not_ge fun ts=>by
    have h:=curve_mono A ts
    linarith only [hit,h,e0]
  have b:√(logSize 1 p)*(t-s)≤C*ε:=by
    have q:=iv t st.le tc
    rw [hit,add_sub_cancel_left] at q
    simpa only [logSize,Nat.cast_one,log_one,add_zero] using q
  have a:K*(√(logSize 1 p)*(t-s))^2≤ε/2:=by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr st.le)) b 2) kp.le).trans ?_
    have u:= (le_div_iff₀ (by positivity:0<2*K*C^2)).mp
      (show ε≤1/(2*K*C^2) from min_le_right ..)
    linarith only [mul_le_mul_of_nonneg_right u e0.le]
  have z:=(abs_le.mp (tay t tc)).2
  rw [abs_of_nonneg (sub_nonneg.mpr st.le),hit] at z
  apply le_of_mul_le_mul_right _ (sub_pos.mpr st)
  rw [mul_assoc,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith only [b,mul_le_mul_of_nonneg_right (z.trans a) cp.le]

/-- The expansion is exact up to a quadratic remainder, with no
sample-size term and a uniform positive lower bound on its slope. -/
theorem curve_taylor (kp:0<κ) (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃K c:ℝ,0<K ∧ 0<c ∧ ∀(p:ℕ)[NeZero p]
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∃Q:ℝ,c*√(logSize 1 p)≤Q ∧ ∀t:ℝ,curve A t∈Icc η (1-η) →
      |curve A t-curve A s-Q*(t-s)| ≤ K*(√(logSize 1 p)*|t-s|)^2:=by
  obtain ⟨K,kl,tay⟩:=central_cube_taylor (M:=M) kp up (half_pos ep) (by linarith)
  obtain ⟨C,cp,inv⟩:=TwoSided.inverse up (half_pos ep) (by linarith)
  refine ⟨K,1/(2*C),kl,by positivity,?_⟩
  intro p _ P A data fac s sc
  have widen(t:ℝ) (tc:curve A t∈Icc η (1-η)):curve A t∈Icc (η/2) (1-η/2):=
    ⟨by linarith only [tc.1,ep],by linarith only [tc.2,ep]⟩
  have q(t:ℝ):=tay p P A data fac s t (widen s sc)
  exact ⟨cubeDerivative P A s,secant_lower data A fac cp kl ep sc
    (fun _ st tc=>inv p P A data fac st (widen s sc) tc) q,fun t tc=>q t (widen t tc)⟩

end OrdinaryWildThreeHalves.EvenFit
