import PriceFactors
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification
abbrev gamma (p:ℕ):=ShiftedInversion.freq p
instance gammaProb (p:ℕ):IsProbabilityMeasure (gamma p):=Measure.pi.instIsProbabilityMeasure _

def mk {p:ℕ}(I:Fin p→Set ℝ)(a:Fin p→ℕ)(A:M p)(u x:Vec p):ℝ:=
  derivProduct I a (u+A.mulVec x)
def markAvg {p:ℕ}(I:Fin p→Set ℝ)(a:Fin p→ℕ)(A:M p)(u:Vec p):ℝ:=
  ∫x,mk I a A u x ∂gamma p
theorem mk_cont {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin p→ℕ)(A:M p)(u:Vec p):
  Continuous (mk I a A u):=by
  apply (prod_cont I hi a).comp
  exact continuous_const.add (Matrix.toLin' A).continuous_of_finiteDimensional
theorem ib_mk {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin p→ℕ)(A:M p)(u:Vec p):
    Integrable (mk I a A u) (gamma p):=
  (integrable_const (μ:=gamma p) (env a)).mono' (mk_cont I hi a A u).aestronglyMeasurable (ae_of_all _ (fun x=>derivProduct_bound I hi a _))

theorem mark_stein {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin (p+1)→ℕ)
    (A:M (p+1))(u:Vec (p+1))(j:Fin (p+1)):
    (∫x,x j*mk I a A u x ∂gamma (p+1))=∑i,A i j*markAvg I (bump a i) A u:=by
  let F:=mk I a A u
  let G:=fun x=>∑i,A i j*mk I (bump a i) A u x
  have b(x):‖G x‖≤∑i,|A i j| *env (bump a i):=by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_))
    rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul_of_nonneg_left (derivProduct_bound I hi _ _) (abs_nonneg _)
  have mG:Continuous G:=continuous_finset_sum _ (fun i _=>continuous_const.mul (mk_cont I hi _ A u))
  have S:=GaussianHolderHeat.coordinate_stein j F G (mk_cont I hi a A u).measurable mG.measurable
    ⟨env a,fun x=>derivProduct_bound I hi a _⟩ ⟨_,b⟩ (fun r t=>marked_path I hi a _ _ t (insert_line A j r u t))
  change (∫x,G x ∂gamma (p+1))=∫x,x j*mk I a A u x ∂gamma (p+1) at S
  rw [←S];dsimp [G,markAvg];rw [integral_finset_sum _ (fun i _=>(ib_mk I hi _ A u).const_mul (A i j))]
  simp only [integral_const_mul]

theorem slopeInt {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin p→ℕ)
    (A B:M p)(u:Vec p)(i:Fin p):
    Integrable (fun x=>B.mulVec x i*mk I a A u x) (gamma p):=by
  have h:=(row_L1 B i).bdd_mul (mk_cont I hi a A u).aestronglyMeasurable ⟨env a,fun x=>derivProduct_bound I hi a _⟩
  simpa only [mul_comm] using h

theorem row_stein {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin (p+1)→ℕ)
    (A B:M (p+1))(u:Vec (p+1))(i:Fin (p+1)):
    (∫x,B.mulVec x i*mk I a A u x ∂gamma (p+1))=∑j,∑l,B i j*A l j*markAvg I (bump a l) A u:=by
  let F:=mk I a A u
  have e(x:Vec (p+1)): B.mulVec x i*F x=∑j,B i j*(x j*F x):=by simp [Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]
  change (∫x,B.mulVec x i*F x ∂gamma (p+1))=_
  simp_rw [e]
  have ii(j):Integrable (fun x:Vec (p+1)=>x j*F x) (gamma (p+1)):=by
    simpa only [F,mul_comm] using (coord_L1 j).bdd_mul (mk_cont I hi a A u).aestronglyMeasurable ⟨env a,fun x=>derivProduct_bound I hi a _⟩
  rw [integral_finset_sum _ (fun j _=>(ii j).const_mul (B i j))]
  simp only [integral_const_mul,F,mark_stein I hi,Finset.mul_sum,mul_assoc]

theorem path_mark {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin p→ℕ)
    (A B:M p)(u:Vec p):
    HasDerivAt (fun t:ℝ=>markAvg I a (A+t • B) u)
      (∑i,∫x,B.mulVec x i*mk I (bump a i) A u x ∂gamma p) 0:=by
  let F:=fun (t:ℝ)=>mk I a (A+t • B) u
  let G:=fun (t:ℝ) (x:Vec p)=>∑i,B.mulVec x i*mk I (bump a i) (A+t • B) u x
  let L:=fun x:Vec p=>∑i,|B.mulVec x i| *env (bump a i)
  have iL:Integrable L (gamma p):=integrable_finset_sum _ (fun i _=>(row_L1 B i).abs.mul_const _)
  have mG(t):Measurable (G t):=Finset.measurable_sum _ fun i _=>
    (show Measurable (fun x=>B.mulVec x i) by unfold Matrix.mulVec dotProduct;fun_prop).mul (mk_cont I hi _ _ u).measurable
  have b(t)(x:Vec p):‖G t x‖≤L x:=by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_))
    rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul_of_nonneg_left (derivProduct_bound I hi _ _) (abs_nonneg _)
  have hd(t)(x:Vec p):HasDerivAt (fun s=>F s x) (G t x) t:=by
    apply marked_path I hi a
    intro i
    have e(s:ℝ):(u+(A+s • B).mulVec x) i=u i+A.mulVec x i+s*B.mulVec x i:=by
      simp [Matrix.add_mulVec,Matrix.smul_mulVec_assoc,add_assoc]
    simp_rw [e]
    simpa using ((hasDerivAt_id t).mul_const (B.mulVec x i)).const_add (u i+A.mulVec x i)
  have v:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=gamma p) (F:=F) (F':=G)
    (by norm_num:(0:ℝ)<1) (Eventually.of_forall (fun t=>(mk_cont I hi a _ u).aestronglyMeasurable))
    (ib_mk I hi a _ u) (mG 0).aestronglyMeasurable (ae_of_all _ fun x t _=>b t x) iL
    (ae_of_all _ fun x t _=>hd t x)).2
  have ev:(∫x,G 0 x ∂gamma p)=∑i,∫x,B.mulVec x i*mk I (bump a i) A u x ∂gamma p:=by
    simp only [G,zero_smul,add_zero];exact integral_finset_sum _ (fun i _=>slopeInt I hi _ A B u i)
  rw [ev] at v;exact v

theorem price_mark {p:ℕ}(I:Fin (p+1)→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin (p+1)→ℕ)
    (A B:M (p+1))(u:Vec (p+1)):
    HasDerivAt (fun t:ℝ=>markAvg I a (A+t • B) u)
      (∑i,∑j,∑l,B i j*A l j*markAvg I (bump (bump a i) l) A u) 0:=by
  simpa only [row_stein I hi] using path_mark I hi a A B u

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.price_mark
