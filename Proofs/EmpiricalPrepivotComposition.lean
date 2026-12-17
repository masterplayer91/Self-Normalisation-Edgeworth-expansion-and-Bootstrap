import EmpiricalRankTransport
open Real Set MeasureTheory
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments

/-- Rowwise algebra for composing the two fitted cdfs. A,B are the already
scaled corrections. The two approximation widths and their Lipschitz budget
may depend arbitrarily on the same observed sample. -/
theorem two_cdf_composition {ι:Type*} [Fintype ι] (v:ι→ℝ)
    (f A B:ℝ→ℝ) (mf:Monotone f) {l r l' r' a u e1 e2 w H:ℝ}
    (u0:0≤u)(us:u≤1/8)(e10:0≤e1)(e20:0≤e2)(wp:0<w)
    (budget:16*(e1+e2+u^2)≤w)
    (Aa:|A a|≤u)(Ba:|B a|≤u)
    (raw:∀t∈Icc l r,|f t-(t+A t)|≤e1 ∧ |A t-A a|≤u*|t-a|)
    (outer:∀z∈Icc l' r',|ecdf v true z-(z+B z)|≤e2)
    (Blip:∀z∈Icc l' r',|B z-B a|≤u*|z-a|)
    (Bcon:∀z∈Ioo l' r',ContinuousAt B z)
    (inside:∀j∈({(-1:ℝ),1}:Finset ℝ),
      let t:=a-A a-B a+j*w
      t∈Icc l r ∧ f t∈Ioo l' r'):
    let t0:=a-A a-B a
    (H≤t0-w → ecdf v false (f H)<a) ∧
    (ecdf v false (f H)<a → H<t0+w):=by
  intro t0
  have mono:Monotone (ecdf v false):=by
    classical
    intro s t st
    unfold ecdf;simp only [Bool.false_eq_true,↓reduceIte]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum;intro i _
    by_cases h:v i<s
    · simp [h,h.trans_le st]
    · simp [h];split <;>norm_num
  have near(t:ℝ)(te:t∈Icc l r)(ft:f t∈Ioo l' r') (dist:|t-a|≤2*u+w):
      |ecdf v false (f t)-(t+A a+B a)|<w:=by
    obtain ⟨ferr,al⟩:=raw t te
    have nd:=strict_cdf_close v (fun z=>z+B z) ft.1 ft.2.le
      (continuousAt_id.add (Bcon _ ft)) outer
    have bl:=Blip _ ⟨ft.1.le,ft.2.le⟩
    have eA:|f t-(t+A a)|≤e1+u*|t-a|:=by
      rw [show f t-(t+A a)=(f t-(t+A t))+(A t-A a) by ring]
      exact (abs_add_le ..).trans (add_le_add ferr al)
    have fx:|f t-a|≤e1+u*(2*u+w)+(2*u+w)+u:=by
      have e:=eA.trans (add_le_add_left (mul_le_mul_of_nonneg_left dist u0) e1)
      rw [show f t-a=(f t-(t+A a))+(t-a)+A a by ring]
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add e dist)) Aa)
    have ct:|ecdf v false (f t)-(t+A a+B a)|≤
        e2+(e1+u*(2*u+w))+u*(e1+u*(2*u+w)+(2*u+w)+u):=by
      rw [show ecdf v false (f t)-(t+A a+B a)=
        (ecdf v false (f t)-(f t+B (f t)))+(f t-(t+A a))+(B (f t)-B a) by ring]
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
        (add_le_add nd (eA.trans (add_le_add_left (mul_le_mul_of_nonneg_left dist u0) e1))))
        (bl.trans (mul_le_mul_of_nonneg_left fx u0)))
    have ue:=mul_le_mul_of_nonneg_right us e10
    have uw:=mul_le_mul_of_nonneg_right us wp.le
    have uus:=mul_le_mul_of_nonneg_right us (sq_nonneg u)
    have uuw:=mul_le_mul_of_nonneg_left uw u0
    nlinarith only [ct,ue,uw,uus,uuw,wp,budget,e10,e20,sq_nonneg u]
  have dist(j:ℝ)(jj:j= -1 ∨ j=1):|t0+j*w-a|≤2*u+w:=by
    rcases jj with rfl|rfl <;> apply abs_le.mpr <;> constructor <;>
      dsimp only [t0] <;> linarith only [(abs_le.mp Aa).1,(abs_le.mp Aa).2,(abs_le.mp Ba).1,(abs_le.mp Ba).2,wp]
  have im:=inside (-1) (by simp)
  have ip:=inside 1 (by simp)
  have m:=near (t0+(-1)*w) im.1 im.2 (dist _ (Or.inl rfl))
  have p:=near (t0+1*w) ip.1 ip.2 (dist _ (Or.inr rfl))
  constructor
  · intro hh
    apply (mono (mf (show H≤t0+(-1)*w by linarith))).trans_lt
    dsimp only [t0] at m ⊢;linarith only [(abs_lt.mp m).2]
  · intro ht
    by_contra! h
    have hm:=mono (mf (show t0+1*w≤H by linarith))
    dsimp only [t0] at p hm;linarith only [(abs_lt.mp p).1,hm,ht]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.two_cdf_composition
