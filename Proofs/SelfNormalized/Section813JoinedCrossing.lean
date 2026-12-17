/-
  §8.13.1 crossing at rate D²/n: the same-data joined crossing for an arbitrary bounded row tilt.
  * `square_block_general`, `half_scatter_general`: the empirical denominator width under a tilt
    `θ·v`, with drift `O(θ)` (generalizes Debraj's `square_block_under_tilt`, `first_half_scatter`).
  * `joined_crossing_general`: the 4.1 joined crossing with abstract half-sum concentration
    `K h + ε`; the floor is `2ε` (Cramér gives `ε` exponentially small).
-/
import SelfNormalized.Section813TangentConc

noncomputable section

open MeasureTheory Real ProbabilityTheory

namespace OrdinaryWildThreeHalves
namespace Section813

theorem square_block_general {n p:ℕ} [NeZero n] (P:ProbabilityMeasure (Vec p))
    {M κ K θ L V:ℝ} (data:dataClass P M κ K) (v:Vec p→ℝ) (vm:Measurable v)
    (v2:Integrable (fun y=>v y^2) (P:Measure (Vec p))) (vV:(∫y,v y^2 ∂(P:Measure (Vec p)))≤V)
    (cap:∀y,|θ*v y|≤L) (j:Fin p) (I:Finset (Fin n)) :
    let Q:=rowTilt P (fun y=>θ*v y) (measurable_const.mul vm) cap
    Integrable (fun x=>(squareBlockMean I j x)^2) (sample Q n) ∧
    (∫x,(squareBlockMean I j x)^2 ∂sample Q n)≤
      2*exp (2*L)*(M+1)/n+2*(exp (2*L)*|θ| *((M+1+V)/2))^2:=by
  intro Q
  let f:=fun y:Vec p=>(y j)^2-1
  have fm:Measurable f:=((measurable_pi_apply j).pow_const 2).sub_const 1
  let m:=∫y,f y ∂(Q:Measure (Vec p))
  let w:=fun x:Rows n p=>(∑i∈I,(f (x i)-m))/(n:ℝ)
  have point(y:Vec p):f y^2≤(y j)^4+1:=by
    dsimp only [f];nlinarith only [sq_nonneg (y j)]
  have fi:Integrable (fun y=>f y^2) (P:Measure (Vec p)):=
    ((data.1 j).2.2.1.add (integrable_const (1:ℝ))).mono' ((fm.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact point y)
  have exf:(∫y,f y^2 ∂(P:Measure (Vec p)))≤M+1:=by
    have h:=integral_mono fi ((data.1 j).2.2.1.add (integrable_const (1:ℝ))) point
    have eq:(∫y:Vec p,(y j)^4+1 ∂(P:Measure (Vec p)))=(∫y,(y j)^4 ∂(P:Measure (Vec p)))+1:=by rw [integral_add (data.1 j).2.2.1 (integrable_const _)];simp
    exact h.trans ((eq.le).trans (add_le_add_right (data.1 j).2.2.2 _))
  have sqi(k:Fin p):Integrable (fun y:Vec p=>(y k)^2) (P:Measure (Vec p)):=by
    apply ((data.1 k).2.2.1.add (integrable_const (1:ℝ))).mono' (((measurable_pi_apply k).pow_const 2).aestronglyMeasurable)
    apply Filter.Eventually.of_forall;intro y;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];change y k^2≤y k^4+1;nlinarith only [sq_nonneg (y k^2-1/2)]
  have ex0:(∫y,f y ∂(P:Measure (Vec p)))=0:=by
    dsimp only [f];rw [integral_sub (sqi j) (integrable_const _),(data.1 j).2.1];simp
  have drift:=finite_second_tilt_drift P f v fm vm fi v2 cap ex0
  have mb:|m|≤exp (2*L)*|θ| *((M+1+V)/2):=drift.trans (mul_le_mul_of_nonneg_left (by linarith only [exf,vV]) (by positivity))
  have fq:Integrable (fun y=>f y^2) (Q:Measure (Vec p)):=integrable_row_tilt P _ cap fi
  have eqf:(∫y,f y^2 ∂(Q:Measure (Vec p)))≤exp (2*L)*(M+1):=
    (tilted_expectation_bound P _ cap fi (fun y=>sq_nonneg _)).trans (mul_le_mul_of_nonneg_left exf (exp_nonneg _))
  have v0:=iid_block_fluctuation_sq Q I f fm fq
  have ni:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ci:(I.card:ℝ)≤n:=by exact_mod_cast (show I.card≤n by simpa only [Finset.card_univ,Fintype.card_fin] using I.card_le_univ)
  have vb:(∫x,(w x)^2 ∂sample Q n)≤exp (2*L)*(M+1)/n:=by
    have f0:=integral_nonneg (μ:=(Q:Measure (Vec p))) fun y=>sq_nonneg (f y)
    calc _ ≤ _:=v0.2
         _ ≤ (n:ℝ)*(exp (2*L)*(M+1))/(n:ℝ)^2:=div_le_div_of_nonneg_right (mul_le_mul ci eqf f0 ni.le) (sq_nonneg _)
         _ = _:=by field_simp;ring
  let d:ℝ:=(I.card:ℝ)/n*m
  have dm:|d|≤|m|:=by rw [show |d|=|(I.card:ℝ)/(n:ℝ)| *|m| from abs_mul ..,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) ni.le)];exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one ni).mpr ci)
  have rows(x:Rows n p):squareBlockMean I j x=w x+d:=by
    dsimp only [squareBlockMean,w,d,f];rw [Finset.sum_sub_distrib (f:=fun i=>(x i j)^2-1) (g:=fun _=>m),Finset.sum_const,nsmul_eq_mul];ring
  have one(x:Rows n p):(squareBlockMean I j x)^2≤2*(w x)^2+2*d^2:=by rw [rows];nlinarith only [sq_nonneg (w x-d)]
  have sm:Measurable (squareBlockMean I j):=by unfold squareBlockMean;fun_prop
  have bi:Integrable (fun x=>(squareBlockMean I j x)^2) (sample Q n):=
    ((v0.1.const_mul 2).add (integrable_const (2*d^2))).mono' ((sm.pow_const 2).aestronglyMeasurable)
       (Filter.Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact one y)
  refine ⟨bi,?_⟩
  have z:=integral_mono bi ((v0.1.const_mul 2).add (integrable_const (2*d^2))) one
  change (∫x,(squareBlockMean I j x)^2 ∂sample Q n)≤(∫x,2*(w x)^2+2*d^2 ∂sample Q n) at z
  rw [integral_add (v0.1.const_mul 2) (integrable_const _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at z
  have dsq:=pow_le_pow_left₀ (abs_nonneg d) (dm.trans mb) 2
  rw [sq_abs] at dsq
  change (∫x,(squareBlockMean I j x)^2 ∂sample Q n)≤2*(∫x,(w x)^2 ∂sample Q n)+2*d^2 at z
  exact z.trans ((add_le_add (mul_le_mul_of_nonneg_left vb (by norm_num : (0:ℝ)≤2))
       (mul_le_mul_of_nonneg_left dsq (by norm_num))).trans_eq (by ring))

theorem half_scatter_general {m n p:ℕ} [NeZero n] [NeZero m] (P:ProbabilityMeasure (Vec p))
    {M κ K θ L V:ℝ} (data:dataClass P M κ K) (v:Vec p→ℝ) (vm:Measurable v)
    (v2:Integrable (fun y=>v y^2) (P:Measure (Vec p))) (vV:(∫y,v y^2 ∂(P:Measure (Vec p)))≤V)
    (cap:∀y,|θ*v y|≤L) (j:Fin p) (small:m≤n) (big:n≤3*m) :
    let Q:=rowTilt P (fun y=>θ*v y) (measurable_const.mul vm) cap
    Integrable (fun x=>(WildTangentStrip.squareHalf n j x)^2) (sample Q m) ∧
    (∫x,(WildTangentStrip.squareHalf n j x)^2 ∂sample Q m)≤
      6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|θ| *((M+1+V)/2))^2:=by
  intro Q
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have mp:0<(m:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have rel(x:Rows m p):WildTangentStrip.squareHalf n j x=(m/n)*squareBlockMean Finset.univ j x:=by
    dsimp only [WildTangentStrip.squareHalf,squareBlockMean]
    field_simp [mp.ne',np.ne'];ring
  have a:=square_block_general (n:=m) P data v vm v2 vV cap j Finset.univ
  have eq(x:Rows m p):(WildTangentStrip.squareHalf n j x)^2=((m/n)^2)*(squareBlockMean Finset.univ j x)^2:=by rw [rel,mul_pow]
  simp_rw [eq]
  refine ⟨a.1.const_mul _,?_⟩
  rw [integral_const_mul]
  have ratio:0≤(m:ℝ)/n:=div_nonneg mp.le np.le
  have ru:(m:ℝ)/n≤1:=(div_le_one np).mpr (by exact_mod_cast small)
  have r2:(m/n:ℝ)^2≤1:=by simpa using pow_le_pow_left₀ ratio ru 2
  have q:=mul_le_of_le_one_left (show 0≤(∫x,(squareBlockMean Finset.univ j x)^2 ∂sample Q m) from integral_nonneg (fun _=>sq_nonneg _)) r2
  have non:0≤M:=(integral_nonneg (μ:=(P:Measure (Vec p))) (fun x=>show 0≤x j^4 by positivity)).trans (data.1 j).2.2.2
  apply (q.trans a.2).trans (add_le_add_right _ _)
  apply (div_le_div_iff₀ mp np).mpr
  have cb:(n:ℝ)≤3*(m:ℝ):=by exact_mod_cast big
  have mul:=mul_le_mul_of_nonneg_left cb (show 0≤2*exp (2*L)*(M+1) by positivity)
  nlinarith only [mul]

/-- **Joined same-data crossing for a general row law.** Each half-sum of the quadratic
tangent concentrates at `K h + ε`; the denominator widths have second moment `S`. -/
theorem joined_crossing_general {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n] (sizes:n=k+m)
    (Q:ProbabilityMeasure (Vec p)) (j:Fin p) {s d Kc ε S:ℝ} (dn:0≤d) (Kn:0≤Kc) (en:0≤ε)
    (conc₁:∀z h:ℝ,0≤h→(sample Q k).real
      {x| |WildTangentStrip.tangentHalf n (s/(2*sqrt n)) j x-z|≤h}≤Kc*h+ε)
    (conc₂:∀z h:ℝ,0≤h→(sample Q m).real
      {x| |WildTangentStrip.tangentHalf n (s/(2*sqrt n)) j x-z|≤h}≤Kc*h+ε)
    (sq₁:Integrable (fun x=>(WildTangentStrip.squareHalf n j x)^2) (sample Q k) ∧
      (∫x,(WildTangentStrip.squareHalf n j x)^2 ∂sample Q k)≤S)
    (sq₂:Integrable (fun x=>(WildTangentStrip.squareHalf n j x)^2) (sample Q m) ∧
      (∫x,(WildTangentStrip.squareHalf n j x)^2 ∂sample Q m)≤S)
    (w₁:Rows k p→ℝ) (w₂:Rows m p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x)
    (wi₁:Integrable w₁ (sample Q k)) (wi₂:Integrable w₂ (sample Q m)) :
    ((sample Q k).prod (sample Q m)).real
        {z| |column (Fin.append z.1 z.2) j-s|≤w₁ z.1+w₂ z.2 ∧ w₁ z.1+w₂ z.2≤d}≤
      Kc*(3*((∫x,w₁ x ∂sample Q k)+(∫y,w₂ y ∂sample Q m))+4*(|s|+d)*S)+2*ε:=by
  let b:=s/(2*sqrt n)
  let v {i:ℕ} (w:Rows i p→ℝ) (x:Rows i p):=3*w x+2*(|s|+d)*(WildTangentStrip.squareHalf n j x)^2
  let E {i l:ℕ} (w:Rows i p→ℝ):Set (Rows i p×Rows l p):=
      {z| |WildTangentStrip.tangentHalf n b j z.1+WildTangentStrip.tangentHalf n b j z.2-s|≤v w z.1}
  have tm {i:ℕ}:Measurable (WildTangentStrip.tangentHalf (m:=i) n b j):=by
    unfold WildTangentStrip.tangentHalf WildTangentStrip.tangentValue;fun_prop
  have price {i l:ℕ} (w:Rows i p→ℝ) (wm:Measurable w) (wi:Integrable w (sample Q i)) (wn:∀x,0≤w x)
      (sq:Integrable (fun x=>(WildTangentStrip.squareHalf n j x)^2) (sample Q i) ∧
        (∫x,(WildTangentStrip.squareHalf n j x)^2 ∂sample Q i)≤S)
      (conc:∀z h:ℝ,0≤h→(sample Q l).real {x| |WildTangentStrip.tangentHalf n b j x-z|≤h}≤Kc*h+ε) :
      ((sample Q i).prod (sample Q l)).real (E (l:=l) w)≤Kc*(3*(∫x,w x ∂sample Q i)+2*(|s|+d)*S)+ε:=by
    have vm:Measurable (v w):=by unfold v WildTangentStrip.squareHalf;fun_prop
    have vi:Integrable (v w) (sample Q i):=(wi.const_mul _).add (sq.1.const_mul _)
    have vn(x):0≤v w x:=add_nonneg (mul_nonneg (by norm_num) (wn _)) (mul_nonneg (by positivity) (sq_nonneg _))
    have tc:∀(a h:ℝ),0≤h→(sample Q l) {y| |WildTangentStrip.tangentHalf n b j y-a|≤h}≤ENNReal.ofReal (Kc*h+ε):=by
      intro a h hn
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (conc a h hn))
    have hs:=half_strip (sample Q i) (sample Q l) (WildTangentStrip.tangentHalf n b j)
      (WildTangentStrip.tangentHalf n b j) (v w) s Kc ε tm tm vm vi vn Kn en tc
    have r:=ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg Kn (integral_nonneg vn)) en) hs
    change ((sample Q i).prod (sample Q l)).real (E (l:=l) w)≤_ at r
    apply r.trans
    have iv:(∫x,v w x ∂sample Q i)=3*(∫x,w x ∂sample Q i)+2*(|s|+d)*(∫x,(WildTangentStrip.squareHalf n j x)^2 ∂sample Q i):=by
      change (∫x,3*w x+2*(|s|+d)*(WildTangentStrip.squareHalf n j x)^2 ∂sample Q i)=_
      rw [integral_add (wi.const_mul 3) (sq.1.const_mul _),integral_const_mul,integral_const_mul]
    rw [iv]
    have := mul_le_mul_of_nonneg_left sq.2 (show 0≤2*(|s|+d) by positivity)
    nlinarith only [this,Kn]
  have e₁:=price (l:=m) w₁ wm₁ wi₁ wn₁ sq₁ conc₂
  have e₂:=price (l:=k) w₂ wm₂ wi₂ wn₂ sq₂ conc₁
  have eM:MeasurableSet (E (l:=k) w₂):=by
    unfold E v WildTangentStrip.tangentHalf WildTangentStrip.tangentValue WildTangentStrip.squareHalf
    apply measurableSet_le <;> fun_prop
  have flip:((sample Q k).prod (sample Q m)).real (Prod.swap ⁻¹' (E (l:=k) w₂))=
      ((sample Q m).prod (sample Q k)).real (E (l:=k) w₂):=
    Measure.measurePreserving_swap.measureReal_preimage eM.nullMeasurableSet
  have sub:{z:Rows k p×Rows m p| |column (Fin.append z.1 z.2) j-s|≤w₁ z.1+w₂ z.2 ∧ w₁ z.1+w₂ z.2≤d}
      ⊆E w₁∪Prod.swap ⁻¹' (E w₂):=by
    rintro ⟨x,y⟩ ⟨hc,cp⟩
    rcases WildTangentStrip.joined_column_strip sizes x y j (add_nonneg (wn₁ x) (wn₂ y)) cp hc with ha|hb
    · exact Or.inl ha
    · apply Or.inr;change |WildTangentStrip.tangentHalf n b j y+WildTangentStrip.tangentHalf n b j x-s|≤_
      rwa [add_comm]
  apply (measureReal_mono sub).trans ((measureReal_union_le _ _).trans _)
  rw [flip]
  apply (add_le_add e₁ e₂).trans_eq;ring

end Section813
end OrdinaryWildThreeHalves
