import SampleEndpoint
import Zero

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CoarseSample
open Specification Experiments GrowingGaussian RowCoefficient

theorem sampleHeight_budget {p:ℕ} (hp:0<p) {D M:ℝ} (mM:0≤M) (hD:1≤D):
    1+sampleHeight M p D ≤ (1+2/sqrt (endpointDecay M))*D*sqrt (ell p) :=by
  have L:1≤ell p:=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have x:1≤sqrt (ell p):=by simpa using sqrt_le_sqrt L
  have c:sqrt (endpointDecay M)>0:=sqrt_pos.mpr (endpointDecay_pos mM)
  have dx:1≤D*sqrt (ell p):=one_le_mul_of_one_le_of_one_le hD x
  have sD:sqrt D≤D:=by nlinarith [sq_sqrt (show 0≤D by linarith),sq_nonneg (sqrt D-1),mul_nonneg (sub_nonneg.mpr hD) (show 0≤D by linarith)]
  have up:sqrt (ell p+D)≤2*D*sqrt (ell p):=by
    have u:sqrt (ell p+D)≤sqrt (ell p)+sqrt D:=by
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      nlinarith [sq_sqrt (by linarith :0≤ell p),sq_sqrt (by linarith :0≤D),mul_nonneg (sqrt_nonneg (ell p)) (sqrt_nonneg D)]
    nlinarith [mul_le_mul_of_nonneg_right hD (sqrt_nonneg (ell p)),mul_le_mul_of_nonneg_left x (show 0≤D by linarith)]
  unfold sampleHeight;rw [sqrt_div (by linarith)]
  have w:=div_le_div_of_nonneg_right up c.le
  nlinarith [show (1+2/sqrt (endpointDecay M))*D*sqrt (ell p)=D*sqrt (ell p)+(2*D*sqrt (ell p))/sqrt (endpointDecay M) by ring]

theorem sampleHeight_estimates {p:ℕ} (hp:0<p) {D M:ℝ} (mM:0≤M) (hD:2≤D):
    let h:=sampleHeight M p D;let ε:=exp (1-D)
    0<h ∧ truncationHeight p D≤h ∧ (p:ℝ)*exp (-endpointDecay M*h^2)≤ε ∧
      2*p*exp (-h^2/4)≤2*ε ∧ ε≤1/2 :=by
  intro h ε
  have L:1≤ell p:=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have z:0<ell p+D:=by linarith
  have cp:=endpointDecay_pos mM
  have hp0:0<h:=sqrt_pos.mpr (div_pos z cp)
  have h2:h^2=(ell p+D)/endpointDecay M:=sq_sqrt (div_pos z cp).le
  have sl:endpointDecay M≤1/128:=min_le_left ..
  have prod:endpointDecay M*h^2=ell p+D:=by rw [h2,mul_div_cancel₀ _ cp.ne']
  have t2:(truncationHeight p D)^2=16*(ell p+D):=by unfold truncationHeight;rw [mul_pow,sq_sqrt z.le];ring
  have ht:truncationHeight p D≤h:=by
    apply le_of_sq_le_sq _ hp0.le;rw [t2,←prod]
    nlinarith only [mul_le_mul_of_nonneg_right sl (sq_nonneg h),sq_nonneg h]
  have e:(p:ℝ)*exp (-endpointDecay M*h^2)≤ε:=by
    rw [neg_mul,prod,←exp_log (show (0:ℝ)<p by positivity)]
    rw [←exp_add];apply exp_le_exp.mpr;unfold ell;linarith
  have eu:ε≤1/2:=by
    apply (exp_le_exp.mpr (show 1-D≤ -1 by linarith)).trans
    rw [exp_neg,←one_div];apply one_div_le_one_div_of_le (by norm_num);nlinarith [add_one_le_exp (1:ℝ)]
  have gi: exp (-h^2/4)≤exp (-endpointDecay M*h^2):=exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right sl (sq_nonneg h),sq_nonneg h])
  exact ⟨hp0,ht,e,by nlinarith [mul_le_mul_of_nonneg_left gi (Nat.cast_nonneg p)],eu⟩

theorem localized_sample_rectangles {p s n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {q M κ K D:ℝ} (mq:3≤q) (lo:(s+1:ℕ)≤q) (hM:0≤M) (hk:0<κ) (hK:0<K) (hD:2≤D)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B) (reg:wScale n p≤1) :
    let h:=sampleHeight M p D;let ε:=exp (1-D);let T:=B∩cube h
    rectangleMass P n (B\T)≤4*ε ∧
    |expansion P A B s n-expansion P A T s n|≤4*rareConstant s κ M*ε ∧
    ∃E:Set (Vec p),isRectangle E ∧ T⊆E ∧ E⊆cube h ∧ ε^4≤gaussianBoundary A E 0 ∧
      (T=E ∨ |expansion P A T s n|+|expansion P A E s n|≤2*rareConstant s κ M*ε) :=by
  obtain ⟨hp0,hg,tail,_,_⟩:=sampleHeight_estimates hp hM hD
  refine ⟨(sample_rectangle_crop hn P mq hM mom std hp0 B).trans (by nlinarith only [tail]),?_⟩
  exact localized_expansion_rectangles_above hn hp P A lo hM hk hK hD hg std mom sp fac rect reg

/-- Genuine zero-skew localization holds without any smallness of the general third-cumulant scale. -/
theorem localized_sample_rectangles_zero {p n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {q M D:ℝ} (mq:3≤q) (hM:0≤M) (hD:3≤D) (std:standardRows P) (mom:momentBound P q M)
    (third:∀i j k,(∫x:Vec p,x i*x j*x k ∂(P:Measure _))=0)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B):
    let h:=sampleHeight M p D;let ε:=exp (1-D);let T:=B∩cube h
    rectangleMass P n (B\T)≤4*ε ∧
    |expansion P A B 2 n-expansion P A T 2 n|≤2*ε ∧
    ∃E:Set (Vec p),isRectangle E ∧ T⊆E ∧ E⊆cube h ∧ ε^4≤gaussianBoundary A E 0 ∧
      (T=E ∨ |expansion P A T 2 n|+|expansion P A E 2 n|≤2*ε) :=by
  intro h ε T
  obtain ⟨hp0,hg,tail,cub,eu⟩:=sampleHeight_estimates hp hM (show 2≤D by linarith)
  have ec:0≤ε:=(exp_pos _).le
  have diag(i:Fin p):(A*A.transpose) i i=1:=(fac i i).trans (std i).2
  let μ:=ProjectedSandwich.factorLaw A
  have qrt:=cube_rect (p:=p) h
  have rt:=rect_inter rect qrt
  have qmb:=cube_mass_bound A diag hp0.le
  have mu:(μ.real (cube h)ᶜ)≤2*ε:=by
    have pair:=measureReal_add_measureReal_compl (μ:=μ) (rect_measurable qrt)
    rw [measureReal_univ_eq_one,ProjectedSandwich.factorLaw_boundary A _ (rect_measurable qrt)] at pair
    linarith
  have zero (E:Set (Vec p)):=CubicWord.zeroExpansion P mq mom std third A E n
  simp only [zero]
  refine ⟨(sample_rectangle_crop hn P mq hM mom std hp0 B).trans (by nlinarith only [tail]),?_,?_⟩
  · rw [←ProjectedSandwich.factorLaw_boundary A _ (rect_measurable rect),←ProjectedSandwich.factorLaw_boundary A _ (rect_measurable rt)]
    have bt:T⊆B:=inter_subset_left
    have b:μ.real B-μ.real T=μ.real (B\T):=(measureReal_diff bt (rect_measurable rt)).symm
    rw [b,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (μ:=μ) (show B\T⊆(cube h)ᶜ from fun x ⟨xb,nt⟩ xc=>nt ⟨xb,xc⟩)).trans mu
  · have e4:ε^4≤ε:=pow_le_of_le_one ec (eu.trans (by norm_num)) (by decide)
    by_cases large:ε^4≤gaussianBoundary A T 0
    · exact ⟨T,rt,Subset.rfl,inter_subset_right,large,Or.inl rfl⟩
    have euq:ε≤1/4:=by
      calc ε≤ exp (-1)*exp (-1):=by rw [←exp_add];apply exp_le_exp.mpr;linarith
           _≤ (1/2:ℝ)*(1/2):=by
            have e:exp (-1)≤1/2:=by rw [exp_neg,←one_div];apply one_div_le_one_div_of_le (by norm_num);nlinarith [add_one_le_exp (1:ℝ)]
            exact mul_le_mul e e (exp_pos _).le (by norm_num)
           _=1/4:=by norm_num
    obtain ⟨E,re,te,ce,eq⟩:=gaussian_enlargement hp A diag hp0.le rt inter_subset_right (le_of_not_ge large) (show ε^4≤gaussianBoundary A (cube h) 0 by linarith)
    exact ⟨E,re,te,ce,eq.ge,Or.inr (by rw [abs_of_nonneg (show 0≤gaussianBoundary A T 0 from ENNReal.toReal_nonneg),abs_of_nonneg (show 0≤gaussianBoundary A E 0 from ENNReal.toReal_nonneg),eq];linarith [le_of_not_ge large])⟩

end SelfNormalized.CoarseSample
