import Enlargement

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder Experiments RowCoefficient

def truncationHeight (p:ℕ) (D:ℝ) := 4*sqrt (ell p+D)

/-- A direct Gaussian marginal tail suffices for the mass of the clipping cube. -/
theorem cube_mass_bound {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (diag:∀i,(A*A.transpose) i i=1) {h:ℝ} (hh:0≤h) :
    1-2*p*exp (-h^2/4)≤gaussianBoundary A (cube h) 0 :=by
  classical
  let μ:=ProjectedSandwich.factorLaw A
  let S:Set ℝ:={x|h<abs x}
  have ms:MeasurableSet S:=measurableSet_lt measurable_const measurable_id.abs
  have marg (i:Fin p): μ.real ((fun x:Vec p=>x i)⁻¹' S)≤2*exp (-h^2/4) := by
    rw [←map_measureReal_apply (measurable_pi_apply i) ms]
    dsimp only [μ]; rw [ProjectedSandwich.factorLaw_marginal A diag i]
    exact normal_tail hh
  have joint:(cube h)ᶜ = ⋃i:Fin p,(fun x:Vec p=>x i)⁻¹' S := by ext x;simp [cube,S]
  have u:=measureReal_iUnion_fintype_le (μ:=μ) (fun i:Fin p=>(fun x:Vec p=>x i)⁻¹' S)
  have b :=u.trans (Finset.sum_le_sum (fun i _=>marg i))
  rw [←joint] at b
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have pair:=measureReal_add_measureReal_compl (μ:=μ) (rect_measurable (cube_rect (p:=p) h))
  rw [measureReal_univ_eq_one,ProjectedSandwich.factorLaw_boundary A _ (rect_measurable (cube_rect (p:=p) h))] at pair
  linarith

private theorem numerics {p:ℕ} (hp:0<p) {D:ℝ} (hD:2≤D) :
    0≤truncationHeight p D ∧
    (p:ℝ)*exp (-(truncationHeight p D)^2/8)≤exp (1-D) ∧
    2*p*exp (-(truncationHeight p D)^2/4)≤1/2 ∧ exp (1-D)≤1/2 :=by
  have n1:1≤(p:ℝ):=by exact_mod_cast hp
  have lp:0≤log p:=log_nonneg n1
  have L:0≤ell p+D:=by unfold ell;linarith
  have h2:(truncationHeight p D)^2=16*(1+log p+D):=by
    unfold truncationHeight;rw [mul_pow,sq_sqrt L];unfold ell;ring
  have e0:exp (-1)≤1/2:=by
    rw [exp_neg,←one_div];apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [Real.add_one_le_exp (1:ℝ)]
  have e1:exp (1-D)≤1/2:= (exp_le_exp.mpr (by linarith)).trans e0
  refine ⟨by unfold truncationHeight;positivity,?_,?_,e1⟩
  · calc (p:ℝ)*exp (-(truncationHeight p D)^2/8)
         = exp (log p - (truncationHeight p D)^2/8) :=by rw [sub_eq_add_neg,exp_add,exp_log (by positivity),neg_div]
       _ ≤ exp (1-D) :=exp_le_exp.mpr (by rw [h2];linarith)
  · have b:(p:ℝ)*exp (-(truncationHeight p D)^2/4) ≤exp (-1)*exp (-1):=by
      calc (p:ℝ)*exp (-(truncationHeight p D)^2/4)
           = exp (log p - (truncationHeight p D)^2/4) :=by rw [sub_eq_add_neg,exp_add,exp_log (by positivity),neg_div]
         _ ≤ exp (-1)*exp (-1) :=by rw [←exp_add];apply exp_le_exp.mpr;rw [h2];linarith
    nlinarith [mul_le_mul e0 e0 (exp_pos (-1)).le (by norm_num : 0≤(1:ℝ)/2)]

/-- All Gaussian-side endpoint localization from the manuscript population assumptions.
The only probabilistic endpoint localization remaining is the tail of the sample statistic. -/
theorem localized_expansion_rectangles_above {p s n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {q M κ K D h:ℝ} (lo:(s+1:ℕ)≤q) (hM:0≤M) (hk:0<κ) (hK:0<K) (hD:2≤D) (hge:truncationHeight p D≤h)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B) (reg:wScale n p≤1) :
    let ε:=exp (1-D);let T:=B∩cube h
    |expansion P A B s n-expansion P A T s n|≤4*rareConstant s κ M*ε ∧
    ∃E:Set (Vec p),isRectangle E ∧ T⊆E ∧ E⊆cube h ∧ ε^4≤gaussianBoundary A E 0 ∧
      (T=E ∨ |expansion P A T s n|+|expansion P A E s n|≤2*rareConstant s κ M*ε) :=by
  let ε:=exp (1-D)
  let T:=B∩cube h
  let C:=rareConstant s κ M
  have diag(i:Fin p):(A*A.transpose) i i=1:=(fac i i).trans (std i).2
  obtain ⟨h0,r0,c0,eu⟩:=numerics hp hD
  have hnn:0≤h:=h0.trans hge
  have sq:=mul_self_le_mul_self h0 hge
  have rem:(p:ℝ)*exp (-h^2/8)≤exp (1-D):= (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [sq] : -h^2/8≤-(truncationHeight p D)^2/8)) (Nat.cast_nonneg _)).trans r0
  have cub:2*p*exp (-h^2/4)≤1/2:=(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [sq] : -h^2/4≤-(truncationHeight p D)^2/4)) (by positivity : 0≤2*(p:ℝ))).trans c0
  have ec:0≤ε:= (exp_pos _).le
  have eu1:ε≤1:=eu.trans (by norm_num)
  have cn:0≤C:=rareConstant_nonneg _ _ hM
  have rt:=rect_inter rect (cube_rect (p:=p) h)
  constructor
  · have bound:=signed_crop_bound hn hp P A lo hM hk hK hnn std mom sp fac rect reg
    exact bound.trans (by dsimp [C,ε] at *;nlinarith [mul_le_mul_of_nonneg_left rem cn])
  · by_cases large:ε^4≤gaussianBoundary A T 0
    · exact ⟨T,rt,Subset.rfl,inter_subset_right,large,Or.inl rfl⟩
    have small:gaussianBoundary A T 0≤ε^4:=le_of_not_ge large
    have e4: ε^4≤1/2 :=(pow_le_of_le_one ec eu1 (by decide : 4≠0)).trans eu
    have enough:=cube_mass_bound A diag hnn
    have high:ε^4≤gaussianBoundary A (cube h) 0 :=e4.trans (by linarith)
    obtain ⟨E,re,te,ce,ge⟩:=gaussian_enlargement hp A diag hnn rt inter_subset_right small high
    refine ⟨E,re,te,ce,ge.ge,Or.inr ?_⟩
    have sml:=signed_small_pair hn hp P A lo hM hk hK std mom sp fac rt re reg (u:=ε^2) (sq_nonneg _) (by convert small using 1;ring) (by rw [ge];apply le_of_eq;ring)
    exact sml.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one ec eu1 (by decide : 2≠0)) (by positivity : 0≤2*C))

theorem localized_expansion_rectangles {p s n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    {q M κ K D:ℝ} (lo:(s+1:ℕ)≤q) (hM:0≤M) (hk:0<κ) (hK:0<K) (hD:2≤D)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) {B:Set (Vec p)} (rect:isRectangle B) (reg:wScale n p≤1) :
    let h:=truncationHeight p D;let ε:=exp (1-D);let T:=B∩cube h
    |expansion P A B s n-expansion P A T s n|≤4*rareConstant s κ M*ε ∧
    ∃E:Set (Vec p),isRectangle E ∧ T⊆E ∧ E⊆cube h ∧ ε^4≤gaussianBoundary A E 0 ∧
      (T=E ∨ |expansion P A T s n|+|expansion P A E s n|≤2*rareConstant s κ M*ε) :=by
  exact localized_expansion_rectangles_above hn hp P A lo hM hk hK hD le_rfl std mom sp fac rect reg

end SelfNormalized.GrowingGaussian
