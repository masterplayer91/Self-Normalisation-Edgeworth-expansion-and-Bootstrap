import Wild42Support
noncomputable section
set_option maxHeartbeats 3100000

-- Scalar Gaussian exponent proof from OrdinaryWildThreeHalves, lines 7712–7835.
/-! ## Integration over a deterministic range of tilts -/

section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

/-- A continuum of tilts covers an exceedance with an unknown denominator.
The narrow window has length exactly the reciprocal denominator. -/
theorem canonical_window_lower {t S V L:ℝ} (tp:0≤t) (vp:0<V) (h:t*V≤S)
    (cap:(t+1)/V≤L) :
    exp ((t^2-1)/2) ≤ ∫l in Set.Icc 0 L,V*exp (l*S-(l*V)^2/2) := by
  let J:=Set.Icc (t/V) ((t+1)/V)
  let I:=Set.Icc 0 L
  let F:=fun l:ℝ=>V*exp (l*S-(l*V)^2/2)
  have jm:MeasurableSet J:=measurableSet_Icc
  have b:t/V≤(t+1)/V:=by gcongr;linarith
  have sub:J⊆I:=fun l hl=>⟨(div_nonneg tp vp.le).trans hl.1,hl.2.trans cap⟩
  have fc:Continuous F:=by dsimp [F];fun_prop
  have ji:IntegrableOn F J:=fc.continuousOn.integrableOn_Icc
  have ii:IntegrableOn F I:=fc.continuousOn.integrableOn_Icc
  have point(l)(hl:l∈J):V*exp ((t^2-1)/2)≤F l:=by
    have lo:t≤l*V:=(div_le_iff₀ vp).mp hl.1
    have hi:l*V≤t+1:=(le_div_iff₀ vp).mp hl.2
    have non:0≤l:=(div_nonneg tp vp.le).trans hl.1
    have sq:(l*V-t)^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),hi,lo]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) vp.le
    nlinarith only [sq,mul_le_mul_of_nonneg_left h non]
  have a:=integral_mono_ae (μ:=volume.restrict J) (integrable_const (V*exp ((t^2-1)/2))) ji
    ((ae_restrict_mem (μ:=volume) jm).mono point)
  rw [integral_const,Measure.real,Measure.restrict_apply_univ] at a
  change (volume (Set.Icc (t/V) ((t+1)/V))).toReal • _≤_ at a
  rw [←Measure.real,Real.volume_real_Icc_of_le b,smul_eq_mul] at a
  have id:((t+1)/V-t/V)*(V*exp ((t^2-1)/2))=exp ((t^2-1)/2):=by field_simp
  rw [id] at a
  exact a.trans (setIntegral_mono_set ii (ae_of_all _ fun l=>mul_nonneg vp.le (exp_pos _).le) (ae_of_all _ sub))

/-- Fubini bound for a family of positive tilts on a compact interval. -/
theorem integrated_window_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (F:Ω→ℝ→ℝ) (fm:Measurable (Function.uncurry F)) (fp:∀x l,0≤F x l)
    {L B b:ℝ} (lp:0≤L) (bp:0<b)
    (ib:∀l∈Set.Icc 0 L, Integrable (fun x=>F x l) μ ∧ (∫x,F x l ∂μ)≤B)
    (E:Set Ω) (em:MeasurableSet E) (eb:∀x∈E,b≤∫l in Set.Icc 0 L,F x l) :
    μ.real E ≤ L*B/b := by
  let ρ:Measure ℝ:=volume.restrict (Set.Icc 0 L)
  haveI:IsFiniteMeasure ρ:=inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) L)))
  have mass:ρ.real univ=L:=by simp [ρ,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal lp]
  have hl:∀ᵐ l ∂ρ,l∈Set.Icc 0 L:=ae_restrict_mem measurableSet_Icc
  have nm:Measurable (fun l=>∫x,‖F x l‖ ∂μ):=fm.norm.stronglyMeasurable.integral_prod_left'.measurable
  have ord(l): (∫x,‖F x l‖ ∂μ)=(∫x,F x l ∂μ):=by
    apply integral_congr_ae;filter_upwards with x;rw [Real.norm_eq_abs,abs_of_nonneg (fp x l)]
  have ii:Integrable (Function.uncurry F) (μ.prod ρ):=by
    apply (integrable_prod_iff' fm.aestronglyMeasurable).mpr
    refine ⟨hl.mono (fun l hx=>(ib l hx).1), (integrable_const B).mono' nm.aestronglyMeasurable ?_⟩
    filter_upwards [hl] with l hx
    change ‖∫x,‖F x l‖ ∂μ‖≤B
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x=>norm_nonneg _)),ord];exact (ib l hx).2
  have ub:=integral_mono_ae ii.integral_prod_right (integrable_const B) (hl.mono (fun l hx=>(ib l hx).2))
  rw [integral_const,mass,smul_eq_mul] at ub
  change (∫l,∫x,F x l ∂μ ∂ρ)≤L*B at ub
  rw [←integral_integral_swap ii] at ub
  have lower:=integral_mono_ae (μ:=μ.restrict E) (integrable_const b) ii.integral_prod_left.integrableOn
    ((ae_restrict_mem em).mono eb)
  rw [setIntegral_const,smul_eq_mul] at lower
  have pos:∀ᵐ x ∂μ,0≤∫l,F x l ∂ρ:=ae_of_all _ fun x=>integral_nonneg (fp x)
  exact (le_div_iff₀ bp).mpr ((lower.trans (setIntegral_le_integral ii.integral_prod_left pos)).trans ub)

end OrdinaryWildThreeHalves
end

/-! ## Fourth-moment lower tail for the sum of squares -/

section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

/-- Exponential lower-denominator tail from truncation of the squares.
Only the second and fourth moments of the original row enter. -/
theorem square_sum_lower_tail {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (n:ℕ) [NeZero n] (X:α→ℝ) (xm:Measurable X) {M:ℝ}
    (fi:Integrable (fun x=>X x^4) (P:Measure α)) (xi:Integrable (fun x=>X x^2) (P:Measure α))
    (var:(∫x,X x^2 ∂(P:Measure α))=1) (four:(∫x,X x^4 ∂(P:Measure α))≤M):
    (sample P n).real {x|(∑i,X (x i)^2)<(n:ℝ)/4}≤2*exp (-(n:ℝ)/(256*(4*(1+M))^2)):=by
  let μ:Measure α:=P
  let B:=4*(1+M)
  let f:=fun x=>min (X x^2) B
  have M0:0≤M:=(integral_nonneg (μ:=μ) (fun x=>show 0≤X x^4 by positivity)).trans four
  have bp:0<B:=by dsimp [B];linarith
  have fm:Measurable f:=(xm.pow_const 2).min measurable_const
  have fp(x):0≤f x:=le_min (sq_nonneg _) bp.le
  have fb(x):|f x|≤B:=by rw [abs_of_nonneg (fp x)];exact min_le_right _ _
  have ii:=int_bdd μ fm fb
  have point(x):X x^2≤f x+X x^4/B:=by
    by_cases h:X x^2≤B
    · dsimp [f];rw [min_eq_left h];linarith only [show 0≤X x^4/B by positivity]
    · have v:B≤X x^2:=(lt_of_not_ge h).le;dsimp [f];rw [min_eq_right v]
      have prod:=mul_le_mul_of_nonneg_left v (sq_nonneg (X x))
      have d:X x^2≤X x^4/B:=(le_div_iff₀ bp).mpr (by nlinarith only [prod])
      linarith only [d,bp]
  have mean: (3/4:ℝ)≤∫x,f x ∂μ:=by
    have b:=integral_mono xi (ii.add (fi.div_const _)) point
    change (∫x,X x^2 ∂μ)≤∫x,f x+X x^4/B ∂μ at b
    rw [integral_add ii (fi.div_const _),integral_div] at b
    change (∫x,X x^2 ∂μ)=1 at var;rw [var] at b
    have c:M/B≤1/4:=(div_le_iff₀ bp).mpr (by dsimp [B];linarith)
    linarith only [b,(div_le_div_of_nonneg_right four bp.le).trans c]
  have bd:(1/4:ℝ)≤4*B:=by dsimp [B];linarith
  have bound:=bounded_iid_average_tail P (n:=n) f fm bp fb (by norm_num : (0:ℝ)<1/4) bd
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have sub:{x:Fin n→α|(∑i,X (x i)^2)<(n:ℝ)/4}⊆{x|1/4≤|blockAverage univ f x-(∫y,f y ∂μ)|}:=by
    intro x hx
    have e: (∑i,f (x i)) ≤ ∑i,X (x i)^2:=sum_le_sum (fun i _=>min_le_left _ _)
    have c:blockAverage univ f x≤1/4:=(div_le_iff₀ np).mpr (by change ∑i,X (x i)^2<(n:ℝ)/4 at hx;linarith only [e,hx])
    exact (show (1/4:ℝ)≤-(blockAverage univ f x-(∫y,f y ∂μ)) from by linarith only [c,mean]).trans (neg_le_abs _)
  apply (measureReal_mono sub).trans
  apply bound.trans_eq
  congr 2
  change -(n:ℝ)*(1/4:ℝ)^2/(16*B^2) = -(n:ℝ)/(256*B^2)
  field_simp [bp.ne']
  ring
  simp
end OrdinaryWildThreeHalves
end
end
