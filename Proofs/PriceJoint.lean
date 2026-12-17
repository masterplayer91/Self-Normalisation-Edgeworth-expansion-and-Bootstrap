import PriceGeometry
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder

theorem path_mark_shift {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin p→ℕ)
    (A B:M p)(u v:Vec p):
    HasDerivAt (fun t:ℝ=>markAvg I a (A+t • B) (u+t • v))
      (∑i : Fin p,(v i*markAvg I (bump a i) A u + ∫x,B.mulVec x i*mk I (bump a i) A u x ∂gamma p)) 0:=by
  let F:=fun (t:ℝ)=>mk I a (A+t • B) (u+t • v)
  let G:=fun (t:ℝ) (x:Vec p)=>∑i,(v i+B.mulVec x i)*mk I (bump a i) (A+t • B) (u+t • v) x
  let L:=fun x:Vec p=>∑i,|v i+B.mulVec x i| * env (bump a i)
  have iL:Integrable L (gamma p):=integrable_finset_sum _ (fun i _=>((integrable_const (μ:=gamma p) (v i)).add (row_L1 B i)).abs.mul_const _)
  have mG(t):Measurable (G t):=Finset.measurable_sum _ fun i _=>
    (measurable_const.add (show Measurable (fun x=>B.mulVec x i) by unfold Matrix.mulVec dotProduct;fun_prop)).mul (mk_cont I hi _ _ _).measurable
  have b(t)(x:Vec p):‖G t x‖≤L x:=by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_))
    rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul_of_nonneg_left (derivProduct_bound I hi _ _) (abs_nonneg _)
  have hd(t)(x:Vec p):HasDerivAt (fun s=>F s x) (G t x) t:=by
    apply marked_path I hi a;intro i
    have e(s:ℝ):((u+s • v)+(A+s • B).mulVec x) i=(u i+A.mulVec x i)+s*(v i+B.mulVec x i):=by
      simp [Matrix.add_mulVec,Matrix.smul_mulVec_assoc];ring
    simp_rw [e]
    simpa using ((hasDerivAt_id t).mul_const (v i+B.mulVec x i)).const_add (u i+A.mulVec x i)
  have tr:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=gamma p) (F:=F) (F':=G)
    (by norm_num:(0:ℝ)<1) (Eventually.of_forall (fun t=>(mk_cont I hi a _ _).aestronglyMeasurable))
    (ib_mk I hi a _ _) (mG 0).aestronglyMeasurable (ae_of_all _ fun x t _=>b t x) iL
    (ae_of_all _ fun x t _=>hd t x)).2
  have ev:(∫x,G 0 x ∂gamma p)=∑i : Fin p,(v i*markAvg I (bump a i) A u+∫x,B.mulVec x i*mk I (bump a i) A u x ∂gamma p):=by
    simp only [G,zero_smul,add_zero,add_mul]
    have il(i:Fin p): Integrable (fun x:Vec p=>v i*mk I (bump a i) A u x+B.mulVec x i*mk I (bump a i) A u x) (gamma p):=((ib_mk I hi _ A u).const_mul (v i)).add (slopeInt I hi _ A B u i)
    rw [integral_finset_sum _ (fun i _=>il i)]
    apply Finset.sum_congr rfl;intro i _;rw [integral_add ((ib_mk I hi _ A u).const_mul (v i)) (slopeInt I hi _ A B u i),integral_const_mul];rfl
  rw [ev] at tr;exact tr

theorem gradient_actual {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(A:M p)(i:Fin p)(u:Vec p):
    ddWord (Fbox I A) [i] u=markAvg I (bump 0 i) A u:=by
  have e:Fbox I A=markedMixture (gamma p) I (fun i x=>A.mulVec x i) (fun _=>0):=funext (markAvg_mixture I 0 A)
  have sm(k):Measurable (fun x=>A.mulVec x k):=by unfold Matrix.mulVec dotProduct;fun_prop
  rw [e,mixture_word_derivative (gamma p) I hi _ sm,markAvg_mixture]
  congr 2;funext k;simp only [bump_apply,List.count_cons,List.count_nil,Pi.zero_apply,beq_iff_eq]

theorem price_shift {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(A B:M (p+1))(u v:Vec (p+1)):
  HasDerivAt (fun t:ℝ=>Fbox I (A+t • B) (u+t • v))
      ((∑i,v i*ddWord (Fbox I A) [i] u)+(∑i,∑j,tangent A B i j*ddWord (Fbox I A) [i,j] u)/2) 0:=by
  let H:M (p+1):=fun i j=>ddWord (Fbox I A) [i,j] u
  change HasDerivAt _ ((∑i,v i*ddWord (Fbox I A) [i] u)+(∑i,∑j,(B*A.transpose+A*B.transpose) i j * H i j)/2) 0
  rw [←gram_contraction A B H (fun i j=>sym_hessian I hi A _ _ u)]
  simp only [H,gradient_actual I hi,hessian_actual I hi]
  simpa only [Fbox,Finset.sum_add_distrib,row_stein I hi] using path_mark_shift I hi (fun _=>0) A B u v

/-- Joint factor and threshold change in physical units. The same Gaussian
probability supplies every nonzero-order derivative on the right-hand side. -/
theorem physical_price_shift {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(C B:M (p+1))
    {σ:ℝ}(sp:0<σ)(u v:Vec (p+1))(D:ℝ→M (p+1))
    (cov:∀t,gram (D t)=gram (C+t • B)+Matrix.diagonal (fun _=>σ^2)):
    HasDerivAt (fun t=>factorBox (D t) I (u+t • v))
      ((∑i,v i*ddWord (factorBox (D 0) I) [i] u)+(∑i,∑j,tangent C B i j*ddWord (factorBox (D 0) I) [i,j] u)/2) 0:=by
  let A':=σ⁻¹ • C;let B':=σ⁻¹ • B
  have c(t:ℝ):σ • (A'+t • B')=C+t • B:=by simp [A',B',smul_add,smul_smul,sp.ne',mul_comm σ t,mul_left_comm σ t]
  have base:D 0*(D 0).transpose=(σ • A')*(σ • A').transpose+Matrix.diagonal (fun _=>σ^2):=by
    have ee:=c 0;simp only [zero_smul,add_zero] at ee;rw [ee];simpa [gram] using cov 0
  let J:= rescaleBox I σ
  have jM(i):MeasurableSet (J i):=(measurable_const.mul measurable_id) (hi i)
  have gr(i:Fin (p+1)):v i*ddWord (factorBox (D 0) I) [i] u=(scaled σ v) i*ddWord (Fbox J A') [i] (scaled σ u):=by
    rw [actual_scaled_word I hi (D 0) A' sp base];simp [J,scaled,div_eq_mul_inv,mul_assoc]
  have he(i j:Fin (p+1)):tangent C B i j*ddWord (factorBox (D 0) I) [i,j] u=tangent A' B' i j*ddWord (Fbox J A') [i,j] (scaled σ u):=by
    rw [actual_scaled_word I hi (D 0) A' sp base]
    simp [J,A',B',tangent,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,pow_two];ring
  have es(t:ℝ):scaled σ (u+t • v)=scaled σ u+t • scaled σ v:=by ext i;simp [scaled,add_div,mul_div_assoc]
  have ec(t:ℝ):factorBox (D t) I (u+t • v)=Fbox J (A'+t • B') (scaled σ u+t • scaled σ v):=by
    have hc:gram (D t)=gram (σ • (A'+t • B'))+Matrix.diagonal (fun _=>σ^2):=by rw [c];exact cov t
    exact (congrFun (actual_scaled I hi _ _ sp hc) _).trans (congrArg (Fbox J (A'+t • B')) (es t))
  simp_rw [gr,he,ec]
  exact price_shift J jM A' B' _ _

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.physical_price_shift
