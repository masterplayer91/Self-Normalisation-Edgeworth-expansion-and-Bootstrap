import AbsoluteJacobian
open MeasureTheory Real Set Finset Filter
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E S F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affine_jet_norm {r j:ℕ}(jr:j≤r)(f:E→F)(fd:ContDiff ℝ r f)
    (A:S→L[ℝ]E)(ap:‖A‖≤1)(a:E)(s:S):
    ‖iteratedFDeriv ℝ j (fun t=>f (a+A t)) s‖≤‖iteratedFDeriv ℝ j f (a+A s)‖:=by
  let H:=fun v:E=>f (a+v)
  have hH:ContDiff ℝ r H:=fd.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ j (H∘A) s‖≤_
  rw [A.iteratedFDeriv_comp_right hH s (by exact_mod_cast jr)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ap)).trans
  change ‖iteratedFDeriv ℝ j (fun z=>f (a+z)) (A s)‖≤_
  rw [iteratedFDeriv_comp_add_left]

/-- The spatial Jacobian field, as a function of the shift, uses only the
first through (r+1)-st joint derivatives of the chart. -/
theorem spatial_jet {r:ℕ}(Φ:E×S→F)(fd:ContDiff ℝ (r+1:ℕ) Φ)
    (L:ℝ)(bound:∀z (j:ℕ),1≤j → j≤r+1 → ‖iteratedFDeriv ℝ j Φ z‖≤L):
    let A:=fun (z:E×S)=>fderiv ℝ (fun x=>Φ (x,z.2)) z.1
    ContDiff ℝ r A ∧ ∀z s (j:ℕ),j≤r → ‖iteratedFDeriv ℝ j (fun t=>A (z,t)) s‖≤L:=by
  intro A
  let I:E→L[ℝ]E×S:=ContinuousLinearMap.inl ℝ E S
  let P:((E×S)→L[ℝ]F)→L[ℝ](E→L[ℝ]F):=(ContinuousLinearMap.compL ℝ E (E×S) F).flip I
  have ip:‖I‖≤1:=I.opNorm_le_bound (by norm_num) (fun x=>by simp [I,Prod.norm_def])
  have pp:‖P‖≤1:=P.opNorm_le_bound (by norm_num) (fun x=>by
    change ‖x.comp I‖≤1*‖x‖
    exact (x.opNorm_comp_le _).trans (by nlinarith only [mul_le_mul_of_nonneg_left ip (norm_nonneg x)]))
  have ar(q:E×S): A q=P (fderiv ℝ Φ q):=by
    have fe:= (fd.differentiable (by simp) q).hasFDerivAt
    have ii:HasFDerivAt (fun x:E=>(x,q.2)) I q.1:=by
      simpa [I,ContinuousLinearMap.inl] using (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    exact (fe.comp q.1 ii).fderiv
  have repr:A=P ∘ (fderiv ℝ Φ):=funext ar
  have dΦ:ContDiff ℝ r (fderiv ℝ Φ):=fd.fderiv_right (by simp)
  have aa:ContDiff ℝ r A:=by rw [repr];exact P.contDiff.comp dΦ
  let Q:S→L[ℝ]E×S:=ContinuousLinearMap.inr ℝ E S
  have qq:‖Q‖≤1:=Q.opNorm_le_bound (by norm_num) (fun x=>by simp [Q,Prod.norm_def])
  refine ⟨aa,?_⟩
  intro z s j jr
  have af:=affine_jet_norm jr A aa Q qq (z,0) s
  simp only [Q,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] at af
  apply af.trans
  rw [repr,P.iteratedFDeriv_comp_left dΦ.contDiffAt (by exact_mod_cast jr)]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) pp).trans
  rw [norm_iteratedFDeriv_fderiv];exact bound _ (j+1) (by omega) (by omega)
end SelfNormalized.ShapeInverse
