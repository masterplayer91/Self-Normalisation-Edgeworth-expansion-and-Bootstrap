import PrimitiveTaylor
open Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem affine_remainder_test {f:E→ℝ}(hf:ContDiff ℝ 3 f)(x r:E){H:ℝ}(h0:0≤H)
    (bd:∀z,|wordD [r,r,r] f z|≤H*‖r‖^3): |singleRem r f x|≤H*‖r‖^3 :=by
  let W (i:ℕ)(t:ℝ):=wordD (List.replicate i r) f (x+t • r)
  have ds(i:ℕ)(hi:i<3)(t:ℝ):HasDerivAt (W i) (W (i+1) t) t:=by
    have hd:Differentiable ℝ (wordD (List.replicate i r) f):=by
      apply ContDiff.differentiable (n:=1) _ (by decide);apply word_smooth (k:=1)
      apply hf.of_le;rw [List.length_replicate];exact_mod_cast (show 1+i ≤3 by omega)
    have hl:HasDerivAt (fun w:ℝ=>x+w • r) r t:=by simpa using ((hasDerivAt_id t).smul_const r).const_add x
    exact (hd _).hasFDerivAt.comp_hasDerivAt t hl
  have B(t:ℝ):|W 3 t|≤H*‖r‖^3:=by
    exact bd (x+t • r)
  have h:=RowCoverage.directional_remainder (W 0) (W 1) (W 2) (W 3) (H*‖r‖^3) 0 (W 0 1)
    (by positivity) (fun t _=>ds 0 (by decide) t) (fun t _=>ds 1 (by decide) t)
    (fun t _=>ds 2 (by decide) t) (fun t _=>B t) (by simp)
  simpa [W,singleRem,List.replicate_succ,wordD] using h

theorem primitive_one_row_test (u s k x:E){f:E→ℝ}(hf:ContDiff ℝ 3 f){H:ℝ}(h0:0≤H)
    (bd:∀w:List E,w.length≤3 → ∀z,|wordD w f z|≤H*normWord w):
    |primitiveRem u s k f x|≤H*primitiveCost u s k:=by
  have h1:=affine_remainder_test hf x (u+s+k) h0 (fun z=>by simpa [normWord,pow_succ,mul_assoc] using bd [u+s+k,u+s+k,u+s+k] (by simp) z)
  have h2:=bd [k] (by simp) x
  have h3:=bd [s+k,u+s+k] (by simp) x
  have h4:=bd [u,s+k] (by simp) x
  simp only [normWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h2 h3 h4
  rw [primitive_decomposition (hf.of_le (by decide))]
  have hA:=abs_add_le (singleRem (u+s+k) f x) (wordD [k] f x)
  have hB:=abs_add_le (singleRem (u+s+k) f x+wordD [k] f x) (wordD [s+k,u+s+k] f x/2)
  have hC:=abs_add_le (singleRem (u+s+k) f x+wordD [k] f x+wordD [s+k,u+s+k] f x/2) (wordD [u,s+k] f x/2)
  simp only [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at hB hC
  unfold primitiveCost
  nlinarith only [h1,h2,h3,h4,hA,hB,hC,show 0≤H*‖s+k‖*‖u+s+k‖ by positivity,show 0≤H*‖s+k‖*‖u‖ by positivity]

theorem primitive_smooth {i:ℕ}(u s k:E){f:E→ℝ}(hf:ContDiff ℝ (i+2:ℕ) f):
    ContDiff ℝ i (primitiveRem u s k f):=by
  have hf':ContDiff ℝ i f:=hf.of_le (by exact_mod_cast (show i ≤ i + 2 by omega))
  have a:ContDiff ℝ i (wordD [u+s] f):=word_smooth _ (hf.of_le (by exact_mod_cast (show i + 1 ≤ i + 2 by omega)))
  have b:ContDiff ℝ i (wordD [u,u] f):=word_smooth _ hf
  exact (hf'.comp (contDiff_id.add contDiff_const)).sub ((hf'.add a).add (b.div_const 2))

theorem primitive_dir_comm (a u s k:E){f:E→ℝ}(hf:ContDiff ℝ 3 f):
    ddir a (primitiveRem u s k f)=primitiveRem u s k (ddir a f) :=by
  have d0:=hf.differentiable (by decide)
  have d1:Differentiable ℝ (wordD [u+s] f):=(word_smooth (k:=1) [u+s] (hf.of_le (by decide : (2:WithTop ℕ∞)≤3))).differentiable (by decide)
  have d2:Differentiable ℝ (wordD [u,u] f):=(word_smooth (k:=1) [u,u] hf).differentiable (by decide)
  have d3:Differentiable ℝ (fun x=>f (x+(u+s+k))):=d0.comp (differentiable_id.add_const _)
  have C1:=dir_dir_comm a (u+s) (hf.of_le (by decide):(ContDiff ℝ 2 f))
  have C2:=dir_dir_comm a u (dir_smooth (k:=2) u hf)
  have C3:=dir_dir_comm a u (hf.of_le (by decide):(ContDiff ℝ 2 f))
  funext x
  let hA:HasFDerivAt (fun z=>f (z+(u+s+k))) (fderiv ℝ f (x+(u+s+k))) x :=
    (hasFDerivAt_comp_add_right _).2 (d0 _).hasFDerivAt
  have hB:=hA.sub (((d0 x).hasFDerivAt.add (d1 x).hasFDerivAt).add ((d2 x).hasFDerivAt.const_smul (2:ℝ)⁻¹))
  have eq:primitiveRem u s k f=fun z=>f (z+(u+s+k))-(f z+wordD [u+s] f z+(2:ℝ)⁻¹ • wordD [u,u] f z):=by
    ext z;simp [primitiveRem,div_eq_inv_mul]
  change fderiv ℝ (primitiveRem u s k f) x a=_
  rw [eq,hB.fderiv]
  change ddir a f (x+(u+s+k))-(ddir a f x+ddir a (ddir (u+s) f) x+(2:ℝ)⁻¹ • ddir a (ddir u (ddir u f)) x)=_
  rw [C1,C2,C3];simp only [primitiveRem,wordD,div_eq_inv_mul,smul_eq_mul]

theorem primitive_word_comm (w:List E)(u s k:E){f:E→ℝ}(hf:ContDiff ℝ (w.length+2:ℕ) f):
    wordD w (primitiveRem u s k f)=primitiveRem u s k (wordD w f) :=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    change ddir a (wordD w (primitiveRem u s k f))=primitiveRem u s k (ddir a (wordD w f))
    rw [ih (hf.of_le (by exact_mod_cast (show w.length+2≤(a::w).length+2 by simp)))]
    apply primitive_dir_comm
    apply word_smooth (k:=3)
    convert hf using 1;congr 1 <;> simp <;> omega

theorem word_append (v w:List E)(f:E→ℝ):wordD (v++w) f=wordD v (wordD w f):=by
  induction v with
  | nil=>rfl
  | cons a v ih=>change ddir a (wordD (v++w) f)=ddir a (wordD v (wordD w f));rw [ih]

/-- Direct two-row bound for arbitrary numerator, scatter and cubic marks.
The only subtracted jets are the means of u+s and the second moment of u.
All six differentiations refer to the underlying score. -/
theorem primitive_two_rows (u s k v t l x:E){f:E→ℝ}(hf:ContDiff ℝ 6 f){H:ℝ}(h0:0≤H)
    (bd:∀i≤6,∀z,‖iteratedFDeriv ℝ i f z‖≤H):
    |primitiveRem u s k (primitiveRem v t l f) x|≤
      (H*primitiveCost v t l)*primitiveCost u s k:=by
  have j0:0≤primitiveCost v t l:=by unfold primitiveCost; positivity
  apply primitive_one_row_test u s k x (primitive_smooth (i:=3) v t l (hf.of_le (by decide))) (mul_nonneg h0 j0)
  intro w hw z
  rw [primitive_word_comm w v t l (hf.of_le (by exact_mod_cast (show w.length+2≤6 by omega)))]
  have w0:0≤normWord w:=by rw [←prod_get_norm];positivity
  have smooth:ContDiff ℝ 3 (wordD w f):=word_smooth (k:=3) w (hf.of_le (by exact_mod_cast (show 3+w.length≤6 by omega)))
  have e:=primitive_one_row_test v t l z smooth (H:=H*normWord w) (mul_nonneg h0 w0)
  rw [mul_right_comm H]
  apply e
  intro v hv p
  rw [←word_append]
  have leng:(v++w).length≤6:=by simp only [List.length_append];omega
  have g:=word_bound (v++w) (hf.of_le (by exact_mod_cast leng)) p (bd _ leng p)
  simpa [normWord,mul_left_comm,mul_comm,mul_assoc] using g
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.primitive_two_rows
