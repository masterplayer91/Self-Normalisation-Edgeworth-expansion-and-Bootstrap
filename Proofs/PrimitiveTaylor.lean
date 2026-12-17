import MixedChart
import PrimitiveBudget
open Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def normWord (w:List E):ℝ:=(w.map (fun a=>‖a‖)).prod

theorem prod_get_norm (w:List E):(∏i:Fin w.length, ‖wordv w i‖)=normWord w:=by
  induction w with
  | nil=>simp [normWord,wordv]
  | cons a w ih=>
    change (∏i:Fin (w.length+1),_) = _;rw [Fin.prod_univ_succ]
    change ‖a‖*(∏i:Fin w.length,‖wordv w i‖)=_
    rw [ih];rfl

theorem word_bound (w:List E){f:E→ℝ}(hf:ContDiff ℝ w.length f)(x:E){H:ℝ}
    (hh:‖iteratedFDeriv ℝ w.length f x‖≤H):
    |wordD w f x|≤H*normWord w:=by
  rw [word_eval w hf,←Real.norm_eq_abs]
  have h:=(iteratedFDeriv ℝ w.length f x).le_opNorm (wordv w)
  rw [prod_get_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hh (by rw [←prod_get_norm];positivity))

def singleRem (r:E)(f:E→ℝ)(x:E):ℝ:=
  f (x+r)-(f x+wordD [r] f x+wordD [r,r] f x/2)

theorem affine_remainder {f:E→ℝ}(hf:ContDiff ℝ 3 f)(x r:E){H:ℝ}(h0:0≤H)
    (bd:∀z,‖iteratedFDeriv ℝ 3 f z‖≤H): |singleRem r f x|≤H*‖r‖^3 :=by
  let W (i:ℕ)(t:ℝ):=wordD (List.replicate i r) f (x+t • r)
  have ds(i:ℕ)(hi:i<3)(t:ℝ):HasDerivAt (W i) (W (i+1) t) t:=by
    have hd:Differentiable ℝ (wordD (List.replicate i r) f):=by
      apply ContDiff.differentiable (n:=1) _ (by decide);apply word_smooth (k:=1)
      apply hf.of_le;rw [List.length_replicate];exact_mod_cast (show 1+i ≤3 by omega)
    have hl:HasDerivAt (fun w:ℝ=>x+w • r) r t:=by simpa using ((hasDerivAt_id t).smul_const r).const_add x
    exact (hd _).hasFDerivAt.comp_hasDerivAt t hl
  have B(t:ℝ):|W 3 t|≤H*‖r‖^3:=by
    have b:=word_bound [r,r,r] (f:=f) hf (x+t • r) (bd _)
    simpa [W,normWord,List.replicate_succ,pow_succ,mul_assoc] using b
  have h:=RowCoverage.directional_remainder (W 0) (W 1) (W 2) (W 3) (H*‖r‖^3) 0 (W 0 1)
    (by positivity) (fun t _=>ds 0 (by decide) t) (fun t _=>ds 1 (by decide) t)
    (fun t _=>ds 2 (by decide) t) (fun t _=>B t) (by simp)
  simpa [W,singleRem,List.replicate_succ,wordD] using h

def primitiveRem (u s k:E)(f:E→ℝ)(x:E):ℝ:=
  f (x+(u+s+k))-(f x+wordD [u+s] f x+wordD [u,u] f x/2)

theorem two_dir (a b:E){f:E→ℝ}(hf:ContDiff ℝ 2 f)(x:E):
   wordD [a,b] f x=fderiv ℝ (fderiv ℝ f) x a b:=by
  have d:Differentiable ℝ (fderiv ℝ f):=(hf.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  change fderiv ℝ (fun y=>fderiv ℝ f y b) x a=_
  rw [fderiv_clm_apply (d x) (differentiableAt_const b)];simp

theorem primitive_decomposition {f:E→ℝ}(hf:ContDiff ℝ 2 f)(u s k x:E):
    primitiveRem u s k f x= singleRem (u+s+k) f x+wordD [k] f x+
      wordD [s+k,u+s+k] f x/2+wordD [u,s+k] f x/2 :=by
  simp only [primitiveRem,singleRem,two_dir _ _ hf]
  change _-(f x+fderiv ℝ f x (u+s)+_/2) = _-(f x+fderiv ℝ f x (u+s+k)+_/2)+fderiv ℝ f x k+_/2+_/2
  simp only [map_add,ContinuousLinearMap.add_apply];ring

theorem primitive_one_row (u s k x:E){f:E→ℝ}(hf:ContDiff ℝ 3 f){H:ℝ}(h0:0≤H)
    (bd:∀i≤3,∀z,‖iteratedFDeriv ℝ i f z‖≤H):
    |primitiveRem u s k f x|≤H*primitiveCost u s k:=by
  have h1:=affine_remainder hf x (u+s+k) h0 (bd 3 le_rfl)
  have h2:=word_bound [k] (hf.of_le (by change 1≤(3:WithTop ℕ∞);decide)) x (bd 1 (by decide) x)
  have h3:=word_bound [s+k,u+s+k] (hf.of_le (by change 2≤(3:WithTop ℕ∞);decide)) x (bd 2 (by decide) x)
  have h4:=word_bound [u,s+k] (hf.of_le (by change 2≤(3:WithTop ℕ∞);decide)) x (bd 2 (by decide) x)
  simp only [normWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h2 h3 h4
  rw [primitive_decomposition (hf.of_le (by decide))]
  have hA:=abs_add_le (singleRem (u+s+k) f x) (wordD [k] f x)
  have hB:=abs_add_le (singleRem (u+s+k) f x+wordD [k] f x) (wordD [s+k,u+s+k] f x/2)
  have hC:=abs_add_le (singleRem (u+s+k) f x+wordD [k] f x+wordD [s+k,u+s+k] f x/2) (wordD [u,s+k] f x/2)
  simp only [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at hB hC
  unfold primitiveCost
  nlinarith only [h1,h2,h3,h4,hA,hB,hC,show 0≤H*‖s+k‖*‖u+s+k‖ by positivity,show 0≤H*‖s+k‖*‖u‖ by positivity]
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.primitive_one_row
