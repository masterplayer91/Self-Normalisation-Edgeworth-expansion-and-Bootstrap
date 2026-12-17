import FaceReservoir
open MeasureTheory Real Set Finset MvPolynomial
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalOrdinary
variable {p k d:ℕ}
def liftMean (F:Frame p k d)(μ:Measure (V p))(i:Fin k):ℝ:=∫y,features F i y ∂μ
def rawLift (F:Frame p k d)(y:V p):EV k:=(EuclideanSpace.equiv (Fin k) ℝ).symm (fun i=>features F i y)
def centeredLift (F:Frame p k d)(μ:Measure (V p))(y:V p):EV k:=(EuclideanSpace.equiv (Fin k) ℝ).symm
  (fun i=>features F i y-liftMean F μ i)
theorem meas_feature (F:Frame p k d)(i:Fin k):Measurable (features F i):=by
  unfold features;simp only [eval_monomial,one_mul,Finsupp.prod];fun_prop
theorem meas_centerLift (F:Frame p k d)(μ:Measure (V p)):Measurable (centeredLift F μ):=
  (EuclideanSpace.measurableEquiv (Fin k)).symm.measurable.comp (measurable_pi_lambda _ (fun i=>(meas_feature F i).sub_const _))
def centeredLiftLaw (F:Frame p k d)(μ:Measure (V p)):Measure (EV k):=μ.map (centeredLift F μ)
instance (F:Frame p k d)(μ:Measure (V p))[IsProbabilityMeasure μ]:IsProbabilityMeasure (centeredLiftLaw F μ):=
  isProbabilityMeasure_map (meas_centerLift F μ).aemeasurable
theorem sup_bounds (v:EV k):‖(fun i=>v i:V k)‖≤‖v‖ ∧ ‖v‖≤sqrt k*‖(fun i=>v i:V k)‖:=by
  let a:V k:=fun i=>v i
  constructor
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i=>PiLp.norm_apply_le _ i)
  · rw [EuclideanSpace.norm_eq]
    have h:=sum_le_sum (s:=univ) (fun i _=>pow_le_pow_left₀ (norm_nonneg (a i)) (norm_le_pi_norm a i) 2)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have hr:=sqrt_le_sqrt h
    rwa [sqrt_mul (Nat.cast_nonneg k),sqrt_sq (norm_nonneg a)] at hr

theorem centered_lift_char (F:Frame p k d)(μ:Measure (V p))(w:EV k):
    ‖charFun (centeredLiftLaw F μ) w‖=‖cf F μ (fun i=>w i)‖:=by
  have point (y:V p):⟪centeredLift F μ y,w⟫=(∑i,w i*features F i y)-(∑i,w i*liftMean F μ i):=by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑i,w i*(features F i y-liftMean F μ i))=_
    simp [mul_sub,sum_sub_distrib]
  unfold charFun centeredLiftLaw
  rw [integral_map (meas_centerLift F μ).aemeasurable
    (show Continuous (fun z:EV k=>Complex.exp (((⟪z,w⟫:ℝ):ℂ)*Complex.I)) by fun_prop).measurable.aestronglyMeasurable]
  simp_rw [point,sub_eq_add_neg,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_mul_const,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one];rfl

theorem centered_lift_properties [NeZero k](F:Frame p k d)(μ:Measure (V p))[IsProbabilityMeasure μ]{U b R ρ:ℝ}
    (u0:0≤U)(bound:∀i,∀ᵐ y ∂μ,|features F i y|≤U)
    (gap:∀t∈band b R,‖cf F μ t‖≤ρ):
    (∀ᵐ x ∂centeredLiftLaw F μ,∀i,|x i|≤2*U) ∧
    (∀i,∫x,x i ∂centeredLiftLaw F μ=0) ∧
    (∀w:EV k,sqrt k*b≤‖w‖→‖w‖≤R→‖charFun (centeredLiftLaw F μ) w‖≤ρ):=by
  have int(i):Integrable (features F i) μ:=(integrable_const (μ:=μ) U).mono' (meas_feature F i).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using bound i)
  have mB(i):|liftMean F μ i|≤U:=by
    simpa only [liftMean,Real.norm_eq_abs,measureReal_univ_eq_one,one_mul,mul_one] using
      (norm_integral_le_of_norm_le_const (C:=U) (by simpa only [Real.norm_eq_abs] using bound i) : ‖∫y,features F i y ∂μ‖≤U*μ.real Set.univ)
  refine ⟨?_,?_,?_⟩
  · apply (ae_map_iff (meas_centerLift F μ).aemeasurable ?_).2
    · filter_upwards [Filter.eventually_all.mpr bound] with y bounded
      intro i
      apply (abs_sub _ _).trans;linarith [bounded i,mB i]
    · rw [Set.setOf_forall];apply MeasurableSet.iInter;intro i;apply measurableSet_le _ measurable_const;exact (show Continuous (fun x:EV k=>x i) by fun_prop).measurable.abs
  · intro i
    unfold centeredLiftLaw
    rw [integral_map (meas_centerLift F μ).aemeasurable (show Continuous (fun z:EV k=>z i) by fun_prop).measurable.aestronglyMeasurable]
    change (∫y,features F i y-liftMean F μ i ∂μ)=0
    rw [integral_sub (int i) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul];exact sub_self _
  · intro w low high;rw [centered_lift_char]
    obtain ⟨l,u⟩:=sup_bounds w
    exact gap _ ⟨le_of_mul_le_mul_left (low.trans u) (sqrt_pos.mpr (by exact_mod_cast NeZero.pos k)),l.trans high⟩

/-- The law used by the moving-face and signed row estimates: the complete
lift of the true normalized retained component, centered by its own mean.
The coordinate envelope is uniform in the sample, shift, and parent law. -/
theorem uniform_retained_centered_lift [NeZero k](F:Frame p k d)(K W:ℝ):
    ∃B:ℝ,0≤B ∧ ∀(n:ℕ)[NeZero n](z:Rows n p){b R ρ e:ℝ}(m:V p),goodSample F K W b R ρ e z→e≤1→‖m‖≤W→
    let μ:=centeredLiftLaw F (keptRows K z m)
    (∀ᵐ x ∂μ,∀i,|x i|≤B) ∧ (∀i,∫x,x i ∂μ=0) ∧
    (∀w:EV k,sqrt k*b≤‖w‖→‖w‖≤R→‖charFun μ w‖≤ρ):=by
  obtain ⟨U,U0,un⟩:=bounded_features F (K+W)
  refine ⟨2*U,by positivity,?_⟩
  intro n _ z b R ρ e m good ep mw
  obtain ⟨_,support,gap⟩:=kept_good_law F z m good ep mw
  apply centered_lift_properties F _ U0 _ gap
  intro i;filter_upwards [support] with y hy
  apply un y _ i
  have t:=norm_add_le (y-m) m
  rw [sub_add_cancel] at t;exact t.trans (add_le_add hy mw)

theorem retained_centered_lift {n:ℕ}[NeZero n][NeZero k](F:Frame p k d)(K W:ℝ):
    ∃B:ℝ,0≤B ∧ ∀(z:Rows n p){b R ρ e:ℝ}(m:V p),goodSample F K W b R ρ e z→e≤1→‖m‖≤W→
    let μ:=centeredLiftLaw F (keptRows K z m)
    (∀ᵐ x ∂μ,∀i,|x i|≤B) ∧ (∀i,∫x,x i ∂μ=0) ∧
    (∀w:EV k,sqrt k*b≤‖w‖→‖w‖≤R→‖charFun μ w‖≤ρ):=(by obtain ⟨B,b0,f⟩:=uniform_retained_centered_lift F K W;exact ⟨B,b0,f n⟩)

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.retained_centered_lift
