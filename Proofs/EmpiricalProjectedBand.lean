import EmpiricalWholeBand
open MeasureTheory Real Set Finset MvPolynomial
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments PolynomialBandShift PolynomialJitter EmpiricalFrequency TrueBoundedComponent
variable {p k d:ℕ}
theorem embed_two (F:Frame p k d)(hd:2≤d)(j:Fin p)(u:Plane):
    ∃v:V k,‖v‖≤‖u‖ ∧ ‖u‖≤2*‖v‖ ∧ ∀x:V p,
      ph F v x=Complex.exp (((⟪lift₂ (x j),u⟫ : ℝ):ℂ)*Complex.I):=by
  classical
  obtain ⟨i,e1⟩:=F.complete (Finsupp.single j 1) (by simp) (by simpa [deg] using (show 1≤d by omega))
  obtain ⟨l,e2⟩:=F.complete (Finsupp.single j 2) (by simp) (by simpa [deg] using hd)
  have il:i≠l:=by
    intro eq
    have hy:=congrFun (congrArg DFunLike.coe (e1.symm.trans (eq ▸ e2))) j
    simpa using hy
  let v:V k:=fun a=>if a=i then u.re else if a=l then u.im else 0
  have vi:v i=u.re:=by simp [v]
  have vl:v l=u.im:=by simp [v,il.symm]
  refine ⟨v,?_,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro a;unfold v;split
    · exact Complex.abs_re_le_norm _
    · split
      · exact Complex.abs_im_le_norm _
      · simp
  · have ur:|u.re|≤‖v‖:=by simpa only [vi,Real.norm_eq_abs] using norm_le_pi_norm v i
    have ui:|u.im|≤‖v‖:=by simpa only [vl,Real.norm_eq_abs] using norm_le_pi_norm v l
    have dec:(u.re:ℂ)+(u.im:ℂ)*Complex.I=u:=Complex.re_add_im _
    have c:=norm_add_le (u.re:ℂ) ((u.im:ℂ)*Complex.I)
    rw [dec,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at c
    linarith
  · intro x
    have mono1:features F i x=x j:=by simp [features,e1,eval_monomial,Finsupp.prod_single_index]
    have mono2:features F l x=(x j)^2:=by simp [features,e2,eval_monomial,Finsupp.prod_single_index]
    have A:∑m,v m*features F m x = u.re*x j+u.im*(x j)^2:=by
      have each(m:Fin k):v m*features F m x=(if m=i then u.re*features F i x else 0)+(if m=l then u.im*features F l x else 0):=by
        by_cases h:m=i <;>by_cases g:m=l <;>simp_all [v]
      simp_rw [each];simp [sum_add_distrib,mono1,mono2]
    unfold ph liftedPhase
    rw [A];congr 2
    rw [Complex.inner]
    simp [lift₂,pt,Complex.mul_re,pow_two,Complex.mul_im]
    <;>ring

theorem projected_char (F:Frame p k d)(hd:2≤d)(μ:Measure (V p))(j:Fin p)
    {a R ρ:ℝ}(gap:∀t∈band a R,‖cf F μ t‖≤ρ)
    (u:Plane)(lo:2*a≤‖u‖)(hi:‖u‖≤R): ‖charFun (liftLaw μ j) u‖≤ρ:=by
  obtain ⟨v,vu,uv,phase⟩:=embed_two F hd j u
  have gv:=gap v ⟨by linarith,vu.trans hi⟩
  unfold charFun liftLaw
  have M:Measurable (fun y:V p=>lift₂ (y j)):=by unfold lift₂ pt;fun_prop
  rw [integral_map M.aemeasurable (show Continuous (fun y:Plane=>Complex.exp (((⟪y,u⟫ : ℝ):ℂ)*Complex.I)) by fun_prop).measurable.aestronglyMeasurable]
  simp_rw [←phase]
  exact gv

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.projected_char
