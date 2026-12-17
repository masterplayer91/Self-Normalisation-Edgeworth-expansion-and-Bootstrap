import SelfNormalized.Section826BoxCanonical
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

variable {T:ℝ} {w:NumSpace p→ℂ} {K:NumSpace p→ℝ}

theorem numWave_antipode (s y:NumSpace p):numWave (-s) y=numWave s (-y):=by
  simp only [numWave,Pi.neg_apply,neg_mul,mul_neg]

theorem wave_int {g:NumSpace p→ℂ} (h:Integrable g) (y:NumSpace p):
    Integrable (fun s=>g s*numWave s y):=by
  apply h.norm.mono' (h.aestronglyMeasurable.mul
    (show Continuous (fun s=>numWave s y) by unfold numWave;fun_prop).aestronglyMeasurable)
  filter_upwards with s
  simp only [Pi.mul_apply,numWave,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,le_refl]

theorem KernelLaw.reflect (q:KernelLaw n T w K):
    KernelLaw n T (fun s=>w (-s)) (fun y=>K (-y)):=by
  refine ⟨q.wc.comp continuous_neg,q.wi.comp_neg,fun _=>q.bd _,?_,
    q.kc.comp continuous_neg,q.ki.comp_neg,fun _=>q.nn _,
    (integral_neg_eq_self K volume).trans q.mass,?_,?_⟩
  · intro s l; exact q.cut _ (by rwa [norm_neg])
  · let A:={y:NumSpace p|1/(n:ℝ)^2≤‖y‖}
    have h:=(Measure.measurePreserving_neg (volume:Measure (NumSpace p))).setIntegral_preimage_emb
      (Homeomorph.neg _).measurableEmbedding K A
    change (∫y in (fun z:NumSpace p=>-z) ⁻¹' A,K (-y))=_ at h
    rw [show (fun z:NumSpace p=>-z) ⁻¹' A=A by ext z;simp [A]] at h
    exact h.trans_le q.tail
  intro y
  have eq:(fun s=>w (-s)*numWave s y)=fun s=>w (-s)*numWave (-s) (-y):=by
    funext s;rw [numWave_antipode,neg_neg]
  rw [eq]
  exact (integral_neg_eq_self (fun s=>w s*numWave s (-y)) volume).trans (q.inv _)

theorem KernelLaw.symmetrize (q:KernelLaw n T w K):
    KernelLaw n T (fun s=>(w s+w (-s))/2) (fun y=>(K y+K (-y))/2):=by
  let t:=q.reflect
  refine ⟨(q.wc.add t.wc).div_const _,(q.wi.add t.wi).div_const _,?_,?_,
    (q.kc.add t.kc).div_const _,(q.ki.add t.ki).div_const _,?_,?_,?_,?_⟩
  · intro s
    rw [norm_div]
    have b:‖w s+w (-s)‖ ≤ 1+1:=(norm_add_le ..).trans (add_le_add (q.bd s) (q.bd (-s)))
    norm_num
    linarith
  · intro s l;rw [q.cut s l,q.cut _ (by rwa [norm_neg]),add_zero,zero_div]
  · intro y; exact div_nonneg (add_nonneg (q.nn _) (q.nn _)) (by norm_num)
  · rw [integral_div,integral_add q.ki t.ki,q.mass,t.mass];norm_num
  · rw [integral_div,integral_add q.ki.integrableOn t.ki.integrableOn]
    exact (div_le_div_of_nonneg_right (add_le_add q.tail t.tail) (by norm_num: (0:ℝ)≤2)).trans_eq
      (by ring)
  intro y
  simp only [div_mul_eq_mul_div,add_mul]
  rw [integral_div,integral_add (wave_int q.wi y) (wave_int t.wi y),q.inv,t.inv]
  push_cast
  rfl

theorem symmetric_kernel_exists (p:ℕ):∃T:ℝ,0<T ∧ ∀n:ℕ,0<n →
    ∃(w:NumSpace p→ℂ) (K:NumSpace p→ℝ),KernelLaw n T w K ∧ (∀s,w (-s)=w s):=by
  obtain ⟨T,tp,h⟩:=kernel_exists p
  refine ⟨T,tp,?_⟩
  intro n hn
  obtain ⟨w,K,q⟩:=h n hn
  exact ⟨_,_,q.symmetrize,fun s=>by simp only [neg_neg, add_comm (w (-s))]⟩

#print axioms symmetric_kernel_exists

end SelfNormalized.TwoRunBounds
end
