import EmpiricalTruncation
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open Experiments Specification EmpiricalMarks

/-- The expectation of a same-fold squared uncentered mark under the iid product
measure, with the exact scale for a fold smaller than the total sample. -/
theorem partial_mark_budget {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
    {m:ℕ}(hm:0<m)(mark:X→ℝ)(meas:Measurable mark)(sq:Integrable (fun x=>mark x^2) μ)
    (scale ref:ℝ) :
    let P:=Measure.pi (fun _:Fin m=>μ)
    (∫x:Fin m→X, (scale * ∑k,(mark (x k)-ref))^2 ∂P) ≤
    2*scale^2*(m:ℝ)*(∫y,mark y^2 ∂μ)+
    2*(scale*(m:ℝ))^2*((∫y,mark y ∂μ)-ref)^2 := by
  intro P
  let e:=(∫ y,mark y ∂μ)
  let v:=fun y=>mark y-e
  have lm:MemLp mark 2 μ:=(memLp_two_iff_integrable_sq meas.aestronglyMeasurable).2 sq
  have lv:MemLp v 2 μ:=lm.sub (memLp_const _)
  have iv:(∫ y,v y ∂μ)=0:=by
    dsimp only [v];rw [integral_sub (lm.integrable (by norm_num)) (integrable_const _),integral_const];simp [e]
  have mv:Measurable v:=meas.sub measurable_const
  obtain ⟨imean,eqmean⟩:=iid_mark_mean_square μ m hm v mv lv iv
  have boundv:(∫ y,v y^2 ∂μ) ≤ ∫ y,mark y^2 ∂μ:=by
    change (∫ y,(mark y-∫t,mark t ∂μ)^2 ∂μ) ≤ _
    rw [←variance_eq_integral meas.aemeasurable]
    exact variance_le_expectation_sq meas.aestronglyMeasurable
  have pos:0<(m:ℝ):=by exact_mod_cast hm
  let a:=scale*(m:ℝ)
  let cn:=2*a^2*(e-ref)^2
  let f:=fun x:Fin m→X=>(scale*∑k,(mark (x k)-ref))^2
  let g:=fun x:Fin m→X=>(2*a^2)*(meanMark v x)^2+cn
  have maj(x:Fin m→X):f x≤g x:=by
    have idt:scale*∑k,(mark (x k)-ref)=a*((meanMark v x)+(e-ref)):=by
      dsimp [meanMark,v,a];rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib];simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp; ring
    dsimp only [f,g,cn];rw [idt]
    nlinarith only [mul_nonneg (sq_nonneg a) (sq_nonneg ((meanMark v x)-(e-ref)))]
  have ig:Integrable g P:=(imean.const_mul _).add (integrable_const _)
  have ifn:Integrable f P:=by
    apply ig.mono' (show Measurable f from by dsimp [f];fun_prop).aestronglyMeasurable
    filter_upwards with x;rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f x by dsimp [f];positivity)];exact maj x
  have b:=integral_mono ifn ig maj
  change (∫ x,f x ∂P)≤_
  apply b.trans
  dsimp only [g]
  rw [integral_add (imean.const_mul _) (integrable_const _),integral_const_mul,integral_const]
  simp [eqmean]
  have bd:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right boundv pos.le) (by positivity:0≤2*a^2)
  dsimp only [a,cn,e] at *
  apply (add_le_add_right bd _).trans_eq
  field_simp;ring

theorem scatter_mark_second {p:ℕ}[NeZero p](P:RowLaw p){h M:ℝ}(mom:momentBound P 3 M)
    (hp:0<h)(i j:Fin p):
    let μ:=(P:Measure (Vec p)); let f:=fun x=>(mask h x) i*(mask h x) j
    Integrable (fun x=>(f x)^2) μ ∧ (∫x,(f x)^2 ∂μ)≤((p:ℝ)*M)/h:=by
  intro μ f
  obtain ⟨_,_,i4,bd⟩:=mask_budget P mom hp
  have me:Measurable f:=by dsimp only [f];exact ((measurable_pi_apply _).comp (mask_meas h)).mul ((measurable_pi_apply _).comp (mask_meas h))
  have le(x):f x^2≤‖mask h x‖^4:=by
    have c(k:Fin p):|(mask h x) k|≤‖mask h x‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (mask h x) k
    have v:|f x|≤‖mask h x‖^2:=by dsimp [f];rw [abs_mul,pow_two];exact mul_le_mul (c i) (c j) (abs_nonneg _) (norm_nonneg _)
    calc f x^2=|f x|^2:=(sq_abs _).symm
         _≤(‖mask h x‖^2)^2:=pow_le_pow_left₀ (abs_nonneg _) v 2
         _= _:=by ring
  have ifn:Integrable (fun x=>f x^2) μ:=i4.mono' (me.pow_const (2:ℕ)).aestronglyMeasurable (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f x))];exact le x))
  exact ⟨ifn,(integral_mono ifn i4 le).trans bd⟩

/-- Every cross-scatter component of the fold correction in the fitted-quantile
Taylor remainder has the claimed linear normalized third-moment order. The
target is the untrimmed population second moment, not the trimmed empirical one. -/
theorem iid_partial_scatter {p:ℕ}[NeZero p](P:RowLaw p){h M:ℝ}
    (mom:momentBound P 3 M)(hp:0<h){m n:ℕ}(hm:0<m)(mn:m≤n)(hs:(n:ℝ)*h^2=1)
    (i j:Fin p):
    let μ:=(P:Measure (Vec p)); let J:=(p:ℝ)*M
    (∫x:Fin m→Vec p,(h^2*∑k,((mask h (x k)) i*(mask h (x k)) j-correl P i j))^2
      ∂(Measure.pi (fun _:Fin m=>μ)))≤2*h*J+2*(h*J)^2:=by
  intro μ J
  let f:=fun x:Vec p=>(mask h x) i*(mask h x) j
  have mf:Measurable f:=by dsimp only [f];exact ((measurable_pi_apply _).comp (mask_meas h)).mul ((measurable_pi_apply _).comp (mask_meas h))
  obtain ⟨im,bm⟩:=scatter_mark_second P mom hp i j
  obtain ⟨_,bias,_,_⟩:=mask_budget P mom hp
  obtain ⟨im3,bd3⟩:=sup_third P mom
  have ixy:Integrable (fun x:Vec p=>x i*x j) μ:=by
    apply ((integrable_const 1).add im3).mono' ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    have comp(k:Fin p):|x k|≤‖x‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x k
    have piece:=mul_le_mul (comp i) (comp j) (abs_nonneg _) (norm_nonneg _)
    apply piece.trans;change ‖x‖*‖x‖≤1+‖x‖^3
    rcases le_total 1 ‖x‖ with lo|lo
    · nlinarith only [mul_nonneg (sq_nonneg ‖x‖) (sub_nonneg.mpr lo)]
    · nlinarith only [mul_le_mul lo lo (norm_nonneg _) (by norm_num:0≤(1:ℝ)),pow_nonneg (norm_nonneg x) 3]
  have ifn:Integrable f μ:=((memLp_two_iff_integrable_sq mf.aestronglyMeasurable).2 im).integrable (by norm_num)
  have muB:|(∫x,f x ∂μ)-correl P i j|≤h*J:=by
    have B:=bias i j
    rw [integral_sub ifn ixy] at B;exact B
  have scaled:0≤h^2*(m:ℝ):=by positivity
  have mm:((m:ℝ):ℝ)≤(n:ℝ):=by exact_mod_cast mn
  have sone:h^2*(m:ℝ)≤1:=by rw [←hs,mul_comm (n:ℝ)];exact mul_le_mul_of_nonneg_left mm (sq_nonneg h)
  have nonJ:0≤J:=(integral_nonneg (fun x:Vec p=>pow_nonneg (norm_nonneg x) 3)).trans bd3
  have b:=(partial_mark_budget μ hm f mf im (h^2) (correl P i j))
  apply b.trans
  apply add_le_add
  · have bm':(∫ x,f x^2 ∂μ)≤J/h:=bm
    have a:=mul_le_mul_of_nonneg_left bm' (by positivity:0≤2*(h^2)^2*(m:ℝ))
    apply a.trans
    have idt:2*(h^2)^2*(m:ℝ)*(J/h)= (2*h*J)*(h^2*(m:ℝ)):=by field_simp;ring
    rw [idt];simpa only [mul_one] using mul_le_mul_of_nonneg_left sone (show 0≤2*h*J by positivity)
  · have a:=pow_le_pow_left₀ (abs_nonneg _) muB 2
    rw [sq_abs] at a
    have b:(h^2*(m:ℝ))^2≤1:=by simpa using pow_le_pow_left₀ scaled sone 2
    have c:=mul_le_mul b a (sq_nonneg _) zero_le_one
    nlinarith only [c]

end SelfNormalized.EmpiricalOrdinary
