import LinearizedFaceCovariance
open MeasureTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalMoments

def meanMark {p m:ℕ}(h:ℝ)(j:Fin p)(x:Rows m p):ℝ:=h^2*∑k,mask h (x k) j
def scatterMark {p m:ℕ}(P:RowLaw p)(h:ℝ)(i j:Fin p)(x:Rows m p):ℝ:=
  h^2*∑k,(mask h (x k) i*mask h (x k) j-correl P i j)
def foldThird {p m:ℕ}(h:ℝ)(x:Rows m p):ℝ:=h^2*∑k,‖mask h (x k)‖^3
def foldWidth {p m:ℕ}(P:RowLaw p)(h:ℝ)(x:Rows m p):ℝ:=
  (∑i,∑j,scatterMark P h i j x^2)+(∑j,meanMark h j x^2)+h*(1+foldThird h x)

theorem meanMark_budget {p:ℕ}[NeZero p](P:RowLaw p){M h:ℝ}(std:standardRows P)
    (mom:momentBound P 3 M)(hp:0<h){m n:ℕ}(hm:0<m)(mn:m≤n)(hs:(n:ℝ)*h^2=1)(j:Fin p):
    let μ:=(P:Measure (Vec p));let J:=(p:ℝ)*M;let Q:=Measure.pi (fun _:Fin m=>μ)
    (∫x:Rows m p,(meanMark h j x)^2 ∂Q)≤2*h^2+2*(h^2*J)^2:=by
  intro μ J Q
  letI:IsProbabilityMeasure μ:=P.2
  have input:=masked_inputs P mom hp
  let W:=fun x:Vec p=>mask h x j
  have mw:Measurable W:=(measurable_pi_apply _).comp (mask_meas h)
  have s2:Integrable (fun x:Vec p=>W x^2) μ:=by
    simpa only [pow_two] using (input.2 j j).2
  have raw:(∫x,W x^2 ∂μ)≤1:=by
    have sq(x:Vec p):W x^2≤(x j)^2:=by
      dsimp [W,mask];split_ifs <;> simp [sq_nonneg]
    have dom:Integrable (fun x:Vec p=>(x j)^2) μ:=by simpa only [pow_two] using (input.2 j j).1
    apply (integral_mono s2 dom sq).trans_eq
    simpa only [pow_two] using (std j).2
  have bias:= (mask_budget P mom hp).1 j
  rw [integral_sub (input.1 j).2 (input.1 j).1,(std j).1,sub_zero] at bias
  change |∫x,W x ∂μ|≤h^2*J at bias
  have b:=partial_mark_budget μ hm W mw s2 (h^2) 0;simp only [sub_zero] at b
  have mm:(m:ℝ)≤(n:ℝ):=by exact_mod_cast mn
  have sone:h^2*(m:ℝ)≤1:=by rw [←hs,mul_comm (n:ℝ)];exact mul_le_mul_of_nonneg_left mm (sq_nonneg _)
  have aa:=mul_le_mul_of_nonneg_left raw (by positivity:0≤2*(h^2)^2*(m:ℝ))
  have bb:=mul_le_mul (pow_le_pow_left₀ (by positivity:0≤h^2*(m:ℝ)) sone 2)
    (pow_le_pow_left₀ (abs_nonneg _) bias 2) (sq_nonneg _) (by norm_num)
  simp only [sq_abs,one_pow,one_mul] at bb
  apply b.trans
  nlinarith only [aa,bb,mul_le_mul_of_nonneg_left sone (sq_nonneg h)]

private theorem squareSum_int {X:Type*}[MeasurableSpace X](μ:Measure X)[IsProbabilityMeasure μ]
    (m:ℕ)(Y:X→ℝ)(me:Measurable Y)(sq:Integrable (fun x=>Y x^2) μ)(c h:ℝ):
    Integrable (fun x:Fin m→X=>(h^2*∑i,(Y (x i)-c))^2) (Measure.pi (fun _:Fin m=>μ)):=by
  have row:MemLp (fun x=>Y x-c) 2 μ:=((memLp_two_iff_integrable_sq me.aestronglyMeasurable).2 sq).sub (memLp_const _)
  have s:=memLp_finset_sum (s:=Finset.univ) (fun (i:Fin m) _=>row.comp_measurePreserving (projection_preserves μ i))
  exact (s.const_mul (h^2)).integrable_sq

theorem foldWidth_budget {p:ℕ}[NeZero p](P:RowLaw p){M h:ℝ}(std:standardRows P)
    (mom:momentBound P 3 M)(hp:0<h){m n:ℕ}(hm:0<m)(mn:m≤n)(hs:(n:ℝ)*h^2=1):
    let μ:=(P:Measure (Vec p));let J:=(p:ℝ)*M;let Q:=Measure.pi (fun _:Fin m=>μ)
    Measurable (foldWidth (m:=m) P h) ∧ (∀x:Rows m p,0≤foldWidth P h x) ∧
    Integrable (foldWidth (m:=m) P h) Q ∧
    (∫x:Rows m p,foldWidth P h x ∂Q)≤
       (p:ℝ)^2*(2*h*J+2*(h*J)^2)+(p:ℝ)*(2*h^2+2*(h^2*J)^2)+h*(1+J):=by
  intro μ J Q
  letI:IsProbabilityMeasure μ:=P.2
  letI:IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  let W:=mask (p:=p) h
  have mw:Measurable W:=mask_meas h
  have cm(j:Fin p):Measurable (fun x:Vec p=>W x j):=(measurable_pi_apply _).comp mw
  have cproj(i:Fin m)(j:Fin p):Measurable (fun x:Rows m p=>W (x i) j):=(cm _).comp (measurable_pi_apply _)
  have wproj(i:Fin m):Measurable (fun x:Rows m p=>W (x i)):=(mw.comp (measurable_pi_apply _))
  have ii(j:Fin p):Integrable (fun x:Rows m p=>meanMark h j x^2) Q:=by
    have raw:=((masked_inputs P mom hp).2 j j).2
    have b:=squareSum_int μ m (fun x=>W x j) (cm _) (by simpa only [pow_two] using raw) 0 h
    simpa only [sub_zero] using b
  have ij(i j:Fin p):Integrable (fun x:Rows m p=>scatterMark P h i j x^2) Q:=
    squareSum_int μ m (fun x=>W x i*W x j) ((cm _).mul (cm _)) (scatter_mark_second P mom hp i j).1 (correl P i j) h
  have iis:=integrable_finset_sum Finset.univ (fun j _=>ii j)
  have ijs(i):=integrable_finset_sum Finset.univ (fun j _=>ij i j)
  have ijss:=integrable_finset_sum Finset.univ (fun i _=>ijs i)
  obtain ⟨i0,b0⟩:=sup_third P mom
  have dom(x:Vec p):‖W x‖^3≤‖x‖^3:=pow_le_pow_left₀ (norm_nonneg _) (mask_small hp x).1 3
  have it:Integrable (fun x=>‖W x‖^3) μ:=i0.mono' (mw.norm.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)];exact dom x)
  have itp(i:Fin m):Integrable (fun x:Rows m p=>‖W (x i)‖^3) Q:=
    ((projection_preserves μ i).integrable_comp (mw.norm.pow_const (3:ℕ)).aestronglyMeasurable).mpr it
  have v3(i:Fin m):(∫x:Rows m p,‖W (x i)‖^3 ∂Q)=∫x,‖W x‖^3 ∂μ:=by
    have e:=integral_map (μ:=Q) (measurable_pi_apply i).aemeasurable ((mw.norm.pow_const (3:ℕ)).aestronglyMeasurable)
    rw [(projection_preserves μ i).map_eq] at e;exact e.symm
  have it3:Integrable (foldThird (m:=m) (p:=p) h) Q:=(integrable_finset_sum _ (fun i _=>itp i)).const_mul _
  have third:(∫x,foldThird (m:=m) (p:=p) h x ∂Q)≤J:=by
    dsimp only [foldThird];rw [integral_const_mul,integral_finset_sum _ (fun i _=>itp i)];simp_rw [v3]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have size:h^2*(m:ℝ)≤1:=by rw [←hs,mul_comm (n:ℝ)];exact mul_le_mul_of_nonneg_left (by exact_mod_cast mn) (sq_nonneg h)
    rw [←mul_assoc]
    simpa only [one_mul] using mul_le_mul size ((integral_mono it i0 dom).trans b0) (integral_nonneg (fun x=>pow_nonneg (norm_nonneg _) _)) zero_le_one
  have itlast:Integrable (fun x:Rows m p=>h*(1+foldThird h x)) Q:=((integrable_const 1).add it3).const_mul h
  refine ⟨?_,?_,(ijss.add iis).add itlast,?_⟩
  · change Measurable (fun x:Rows m p=>(∑i,∑j,(h^2*∑k,(W (x k) i*W (x k) j-correl P i j))^2)+(∑j,(h^2*∑k,W (x k) j)^2)+h*(1+h^2*∑k,‖W (x k)‖^3))
    fun_prop
  · intro x;dsimp [foldWidth,foldThird];positivity
  dsimp only [foldWidth]
  have joint: Integrable (fun x:Rows m p=>(∑i,∑j,scatterMark P h i j x^2)+(∑j,meanMark h j x^2)) Q:=ijss.add iis
  rw [integral_add joint itlast,integral_add ijss iis,integral_finset_sum _ (fun i _=>ijs i),
      integral_finset_sum _ (fun i _=>ii i),integral_const_mul,integral_add (integrable_const 1) it3,integral_const]
  simp_rw [integral_finset_sum _ (fun j _=>ij _ j)]
  simp only [measureReal_univ_eq_one,one_smul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (add_le_add_left third 1) hp.le)
  apply add_le_add
  · apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>iid_partial_scatter P mom hp hm mn hs i j))).trans_eq;simp;ring
  · apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>meanMark_budget P std mom hp hm mn hs j)).trans_eq;simp;ring
end SelfNormalized.OrdinaryCLT
