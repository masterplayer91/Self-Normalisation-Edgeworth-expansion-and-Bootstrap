import ShapeInverse
open MeasureTheory Real Set
open scoped NNReal ContDiff
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Global simultaneous coordinate change U(y,m)−b(hU(y,m),m)=y for
a fitted orthant. A fixed rescaling of the nuisance coordinates handles
large sensitivity in m. The smallness requirement on h only concerns the
numerator feedback. -/
theorem moving_chart {r:ℕ}(hr:1≤r)(b:E×V→E)(hb:ContDiff ℝ r b)
    (C:ℝ≥0)(lip:LipschitzWith C b)(h ε:ℝ)(ep:0<ε)
    (small:(C:ℝ)*max |h| ε≤1/2)(M:ℝ)(bnd:∀t,‖b t‖≤M):
    ∃U:E×V→E,ContDiff ℝ r U ∧
      (∀y m,U (y,m)-b (h • U (y,m),m)=y) ∧
      (∀u m,U (u-b (h • u,m),m)=u) ∧
      (∀y m,‖U (y,m)-y‖≤M) ∧
      (∀y m y' m',‖U (y,m)-U (y',m')‖≤
        2*max ‖y-y'‖ (ε⁻¹*‖m-m'‖)):=by
  let G:=fun z:E×V=>(b (h • z.1,ε • z.2),(0:V))
  have coef(x y:E×V):‖(h • x.1,ε • x.2)-(h • y.1,ε • y.2)‖≤max |h| ε*‖x-y‖:=by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ep]
    exact max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (le_trans (abs_nonneg h) (le_max_left _ _)))
                 (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (le_trans ep.le (le_max_right _ _)))
  have glip:LipschitzWith (1/2:ℝ≥0) G:=by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    change max ‖b (h • x.1,ε • x.2)-b (h • y.1,ε • y.2)‖ ‖(0:V)-0‖≤_
    simp only [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
    apply (lipschitzWith_iff_norm_sub_le.mp lip _ _).trans
    apply (mul_le_mul_of_nonneg_left (coef x y) C.coe_nonneg).trans
    simpa only [←mul_assoc,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using mul_le_mul_of_nonneg_right small (norm_nonneg (x-y))
  have gdiff:ContDiff ℝ r G:=(hb.comp ((contDiff_fst.const_smul h).prodMk (contDiff_snd.const_smul ε))).prodMk contDiff_const
  obtain ⟨e,ee,reg,invLip,_⟩:=inverse_of_half hr G gdiff glip
  let lift:=fun z:E×V=>(z.1,ε⁻¹ • z.2)
  let U:=fun z:E×V=>(e.symm (lift z)).1
  have identity(y:E)(m:V):e (U (y,m),ε⁻¹ • m)=(y,ε⁻¹ • m):=by
    have eqn:=ee (e.symm (lift (y,m)))
    rw [e.apply_symm_apply] at eqn
    have snd:=congrArg Prod.snd eqn
    change ε⁻¹ • m=(e.symm (lift (y,m))).2-0 at snd
    simp only [sub_zero] at snd
    have rep:(U (y,m),ε⁻¹ • m)=e.symm (lift (y,m)):=Prod.ext rfl snd
    rw [rep,e.apply_symm_apply]
  have id'(y:E)(m:V):U (y,m)-b (h • U (y,m),m)=y:=by
    have eqn:=identity y m
    rw [ee] at eqn
    simpa only [G,Prod.fst_sub,smul_smul,mul_inv_cancel₀ ep.ne',one_smul] using congrArg Prod.fst eqn
  have comp(u:E)(m:V): U (u-b (h • u,m),m)=u:=by
    have e0:e (u,ε⁻¹ • m)=(u-b (h • u,m),ε⁻¹ • m):=by
      rw [ee];ext <;>simp [G,smul_smul,ep.ne']
    have e1:=identity (u-b (h • u,m)) m
    exact congrArg Prod.fst (e.injective (e1.trans e0.symm))
  have um:ContDiff ℝ r U:=(reg.comp (contDiff_fst.prodMk (contDiff_snd.const_smul ε⁻¹))).fst
  refine ⟨U,um,id',comp,?_,?_⟩
  · intro y m
    have eqn:U (y,m)-y=b (h • U (y,m),m):=by
      have t:=id' y m
      calc _=U (y,m)-(U (y,m)-b (h • U (y,m),m)):=congrArg (U (y,m)-·) t.symm
           _=_:=by abel
    rw [eqn];exact bnd _
  · intro y m y' m'
    have ineq:=lipschitzWith_iff_norm_sub_le.mp invLip (lift (y,m)) (lift (y',m'))
    apply (norm_fst_le (e.symm (lift (y,m))-e.symm (lift (y',m')))).trans
    simpa only [lift,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ep),NNReal.coe_ofNat] using ineq
end SelfNormalized.ShapeInverse
