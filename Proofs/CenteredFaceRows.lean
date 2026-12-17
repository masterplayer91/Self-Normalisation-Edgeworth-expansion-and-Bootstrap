import CenteredLiftReservoir
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalOrdinary
variable {p k d:ℕ}[NeZero p]
def faceCenter (F:Frame p k d)(μ:Measure (V p))(s:Fin p→ℝ)(Q:Fin p→Fin k→ℝ)(j:Fin p):ℝ:=
  -∑i,faceMat F s Q j i*liftMean F μ i

def centeredFaceLaw (F:Frame p k d)(μ:Measure (V p))(s:Fin p→ℝ)(Q:Fin p→Fin k→ℝ):Measure (EV p):=
  μ.map (faceMap F s (faceCenter F μ s Q) Q)

instance (F:Frame p k d)(μ:Measure (V p))[IsProbabilityMeasure μ](s:Fin p→ℝ)(Q:Fin p→Fin k→ℝ):
    IsProbabilityMeasure (centeredFaceLaw F μ s Q):=isProbabilityMeasure_map (face_meas ..).aemeasurable

/-- A retained face innovation is centered by its own conditional mean.
An arbitrary external fitted constant only translates the frozen part. -/
theorem face_center_eq (F:Frame p k d)(μ:Measure (V p))(s c:Fin p→ℝ)(Q:Fin p→Fin k→ℝ)(x:V p)(j:Fin p):
    faceMap F s c Q x j=faceMap F s (faceCenter F μ s Q) Q x j+(c j-faceCenter F μ s Q j):=by
  change c j+_=faceCenter _ _ _ _ _ + _ + (c j- _);ring

theorem centered_face_properties (F:Frame p k d)(hd:1≤d)(μ:Measure (V p))[IsProbabilityMeasure μ]
    {B U b R ρ:ℝ}(B1:1≤B)(U0:0≤U)(sup:∀i,∀ᵐ y ∂μ,|features F i y|≤U)
    (gap:∀t∈band b R,‖cf F μ t‖≤ρ)(s:Fin p→ℝ)(Q:Fin p→Fin k→ℝ)(signs:∀j,|s j|=1)(bound:∀j i,|Q j i|≤B):
    let ν:=centeredFaceLaw F μ s Q
    (∀ᵐ z ∂ν,∀i,|z i|≤(k:ℝ)*B*(2*U)) ∧ (∀i,∫z,z i ∂ν=0) ∧
    (∀v:EV p,sqrt p*b≤‖v‖→(p:ℝ)*B*‖v‖≤R→‖charFun ν v‖≤ρ):=by
  intro ν
  let m:=faceCenter F μ s Q
  have int(i):Integrable (features F i) μ:=(integrable_const (μ:=μ) U).mono' (meas_feature F i).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using sup i)
  have mbi(i):|liftMean F μ i|≤U:=by
    simpa only [liftMean,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
      (norm_integral_le_of_norm_le_const (C:=U) (by simpa only [Real.norm_eq_abs] using sup i) : ‖∫y,features F i y ∂μ‖≤U*μ.real Set.univ)
  have bM(j i):|faceMat F s Q j i|≤B:=by
    unfold faceMat
    by_cases la:F.ex i=Finsupp.single j 1
    · rw [if_pos la,signs];exact B1
    · rw [if_neg la];by_cases bi:deg (F.ex i)=2
      · rw [if_pos bi];exact bound j i
      · rw [if_neg bi,abs_zero];linarith
  have rep (x:V p)(j:Fin p):faceMap F s m Q x j=∑i,faceMat F s Q j i*(features F i x-liftMean F μ i):=by
    change -(∑i,faceMat F s Q j i*liftMean F μ i)+_=_
    simp [mul_sub,sum_sub_distrib];ring
  refine ⟨?_,?_,transformed_gap F hd μ s m Q B1 signs bound gap⟩
  · apply (ae_map_iff (face_meas F s m Q).aemeasurable ?_).mpr
    · filter_upwards [Filter.eventually_all.mpr sup] with x bx
      intro j;rw [rep]
      apply (abs_sum_le_sum_abs ..).trans
      have hp:=sum_le_sum (s:=univ) (fun i _=>show |faceMat F s Q j i*(features F i x-liftMean F μ i)|≤B*(2*U) by
        rw [abs_mul];apply mul_le_mul (bM j i) _ (abs_nonneg _) (by linarith)
        exact (abs_sub ..).trans (by linarith [bx i,mbi i]))
      apply hp.trans_eq;simp;ring
    · rw [Set.setOf_forall];apply MeasurableSet.iInter;intro i
      exact measurableSet_le (show Continuous (fun x:EV p=>x i) by fun_prop).measurable.abs measurable_const
  · intro j;change (∫z,z j ∂μ.map (faceMap F s m Q))=0
    rw [integral_map (face_meas ..).aemeasurable (show Continuous (fun z:EV p=>z j) by fun_prop).measurable.aestronglyMeasurable]
    have ii(i:Fin k):Integrable (fun x=>faceMat F s Q j i*(features F i x-liftMean F μ i)) μ:=((int i).sub (integrable_const _)).const_mul _
    simp_rw [rep];rw [integral_finset_sum _ (fun i _=>ii i)]
    apply sum_eq_zero;intro i _
    rw [integral_const_mul,integral_sub (int i) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    simp [liftMean]

theorem retained_face (F:Frame p k d)(hd:1≤d)(K W:ℝ){B:ℝ}(B1:1≤B):
    ∃D:ℝ,0≤D ∧ ∀(N:ℕ)[NeZero N](z:Rows N p){b R ρ e:ℝ}(m:V p),goodSample F K W b R ρ e z→e≤1→‖m‖≤W→
    ∀(s:Fin p→ℝ)(Q:Fin p→Fin k→ℝ),(∀j,|s j|=1)→(∀j i,|Q j i|≤B)→
    let μ:=centeredFaceLaw F (keptRows K z m) s Q
    (∀ᵐ x ∂μ,∀i,|x i|≤D) ∧ (∀i,∫x,x i ∂μ=0) ∧
    (∀w:EV p,sqrt p*b≤‖w‖→(p:ℝ)*B*‖w‖≤R→‖charFun μ w‖≤ρ):=by
  obtain ⟨U,U0,ub⟩:=bounded_features F (K+W)
  refine ⟨(k:ℝ)*B*(2*U),by positivity,?_⟩
  intro N _ z b R ρ e m good ep mw s Q sg qB
  obtain ⟨_,supp,gap⟩:=kept_good_law F z m good ep mw
  apply centered_face_properties F hd _ B1 U0 _ gap s Q sg qB
  intro i;filter_upwards [supp] with y hy
  apply ub y _ i
  have h:=norm_add_le (y-m) m;rw [sub_add_cancel] at h
  exact h.trans (add_le_add hy mw)

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.retained_face
