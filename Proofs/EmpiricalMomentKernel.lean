import EmpiricalLiftProjection
open MeasureTheory Set Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification

/-- Each of the d factors is one coordinate difference of two selected rows.
The same row label may be reused arbitrarily across factors. -/
def differenceKernel {k d p:ℕ} (i j:Fin d→Fin k) (coord:Fin d→Fin p) (y:Fin k→Vec p):ℝ:=
  ∏v,(y (i v) (coord v)-y (j v) (coord v))

theorem measurable_differenceKernel {k d p:ℕ} (i j:Fin d→Fin k)(coord:Fin d→Fin p):
    Measurable (differenceKernel i j coord):=by unfold differenceKernel;fun_prop

private theorem coordSix {p n:ℕ}(P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(i:Fin n)(c:Fin p):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    Integrable (fun x:Fin n→Vec p=>|x i c|^6) μ ∧
    (∫x:Fin n→Vec p,|x i c|^6 ∂μ)≤M:=by
  intro μ
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have mp:=EmpiricalMoments.projection_preserves (P:Measure (Vec p)) i
  have lp:Integrable (fun y:Vec p=>|y c|^6) (P:Measure (Vec p)):=by
    convert (mom c).1 using 1;funext y;exact (rpow_natCast _ 6).symm
  have h:Measurable (fun y:Vec p=>|y c|^6):=by fun_prop
  refine ⟨(mp.integrable_comp h.aestronglyMeasurable).2 lp,?_⟩
  have eq:=integral_map (μ:=μ) (measurable_pi_apply i).aemeasurable (h.aestronglyMeasurable (μ:=μ.map (fun x=>x i)))
  rw [mp.map_eq] at eq
  apply eq.symm.trans_le
  convert (mom c).2 using 1
  congr 1;funext y;exact (rpow_natCast _ 6).symm

private theorem kernel_pointwise {k d p:ℕ} (i j:Fin d→Fin k) (coord:Fin d→Fin p)
    (dpos:0<d)(d6:d≤6)(y:Fin k→Vec p):
    |differenceKernel i j coord y|≤(2:ℝ)^d*(1+∑t:Fin k,∑c:Fin p,|y t c|^6):=by
  classical
  haveI:Nonempty (Fin d):=⟨⟨0,dpos⟩⟩
  let V:=Finset.univ.image (fun v:Fin d=>max |y (i v) (coord v)| |y (j v) (coord v)|)
  have vn:V.Nonempty:=Finset.univ_nonempty.image _
  let z:=V.max' vn
  have zm:z∈V:=max'_mem _ _
  obtain ⟨v,_,vm⟩:=mem_image.mp zm
  have large(w:Fin d):max |y (i w) (coord w)| |y (j w) (coord w)|≤z:=
    le_max' V _ (mem_image_of_mem _ (mem_univ _))
  have z0:0≤z:=((abs_nonneg _).trans (le_max_left ..)).trans (large v)
  have bound(w:Fin d):|y (i w) (coord w)-y (j w) (coord w)|≤2*z:=by
    have a:|y (i w) (coord w)|≤z:=(le_max_left ..).trans (large w)
    have b:|y (j w) (coord w)|≤z:=(le_max_right ..).trans (large w)
    linarith only [abs_sub (y (i w) (coord w)) (y (j w) (coord w)),a,b]
  have P:|differenceKernel i j coord y|≤(2*z)^d:=by
    dsimp only [differenceKernel]
    rw [Finset.abs_prod]
    simpa using (Finset.prod_le_prod (s:=Finset.univ) (fun w _=>abs_nonneg _) (fun w _=>bound w))
  let S:=∑t:Fin k,∑c:Fin p,|y t c|^6
  have S0:0≤S:=by dsimp only [S];positivity
  have atom(t:Fin k)(c:Fin p):|y t c|^6≤S:=by
    apply (Finset.single_le_sum (s:=Finset.univ) (f:=fun a:Fin p=>|y t a|^6) (fun _ _=>by positivity) (mem_univ c)).trans
    exact Finset.single_le_sum (f:=fun t:Fin k=>∑c:Fin p,|y t c|^6) (fun _ _=>by positivity) (mem_univ t)
  have zp:z^6≤S:=by
    rw [←vm]
    rcases le_total |y (i v) (coord v)| |y (j v) (coord v)| with le|ge
    · rw [max_eq_right le];apply atom
    · rw [max_eq_left ge];apply atom
  have zd:z^d≤1+S:=by
    rcases le_total z 1 with little|big
    · linarith only [pow_le_one₀ z0 little (n:=d),S0]
    · linarith only [pow_le_pow_right₀ big d6,zp]
  rw [mul_pow] at P
  exact P.trans (mul_le_mul_of_nonneg_left zd (by positivity))

/-- Genuine iid integration of the collision term, including tuples that
repeat labels: d≤6 coordinate differences cost only a sixth marginal moment. -/
theorem integrated_kernel {k d p n:ℕ} (i j:Fin d→Fin k) (coord:Fin d→Fin p)
    (dpos:0<d)(d6:d≤6)(P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(σ:Fin k→Fin n):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    let G:=fun y:Fin n→Vec p=>differenceKernel i j coord (fun t=>y (σ t))
    Integrable G μ ∧ |∫y,G y ∂μ|≤(2:ℝ)^d*(1+(k:ℝ)*p*M):=by
  intro μ G
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  haveI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let S:=fun y:Fin n→Vec p=>∑t:Fin k,∑c:Fin p,|y (σ t) c|^6
  have si:Integrable S μ:=integrable_finset_sum _ (fun t _=>integrable_finset_sum _ (fun c _=>(coordSix P mom (σ t) c).1))
  have total:(∫y,S y ∂μ)≤(k:ℝ)*p*M:=by
    dsimp only [S]
    rw [integral_finset_sum _ (fun t _=>integrable_finset_sum _ (fun c _=>(coordSix P mom (σ t) c).1))]
    simp_rw [integral_finset_sum _ (fun c _=>(coordSix P mom _ c).1)]
    apply (Finset.sum_le_sum (fun t _=>Finset.sum_le_sum (fun c _=>(coordSix P mom (σ t) c).2))).trans_eq
    simp;ring
  have hi:Integrable (fun y=>(2:ℝ)^d*(1+S y)) μ:= (integrable_const 1 |>.add si).const_mul _
  have pt(y):|G y|≤2^d*(1+S y):=kernel_pointwise i j coord dpos d6 _
  have ms:Measurable G:=(measurable_differenceKernel i j coord).comp (measurable_pi_lambda _ (fun t=>measurable_pi_apply (σ t)))
  have gi:Integrable G μ:=hi.mono' ms.aestronglyMeasurable (ae_of_all _ pt)
  refine ⟨gi,?_⟩
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono gi.norm hi (fun y=>pt y)).trans
  rw [integral_const_mul,integral_add (integrable_const _) si,integral_const,measureReal_univ_eq_one,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left total 1) (by positivity)
end SelfNormalized.EmpiricalPrepivot
