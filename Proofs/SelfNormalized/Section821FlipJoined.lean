import SelfNormalized.Section821Flip
import SelfNormalized.Section821Lower
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
theorem flip_joined {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n] [NeZero p] {f:Vec p→ℝ}
    (sizes:n=k+m) (bal₁:n≤3*k) (bal₂:n≤3*m)
    (P:ProbabilityMeasure (Vec p)) {M κ K L a hi:ℝ}
    (sc:Score P f A) (data:dataClass P M κ K) (ℓ j:Fin p) (hp:0≤hi) (acap:|a| *hi≤L)
    {s d u γ c:ℝ} (dn:0≤d) (cp:0<c) (ac:Strip L u γ A c) (gap:projectedGap P 1 u γ)
    (w₁:Rows k p→ℝ) (w₂:Rows m p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x)
    (v1:∀x,(shift n f x)^2≤w₁ x) (v2:∀x,(shift n f x)^2≤w₂ x):
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₂:=(sample P m).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let scatter:=6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a| *((M+2)/2))^2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    (μ₁.prod μ₂).real {z| changed n f s j (Fin.append z.1 z.2) ∧ w₁ z.1+w₂ z.2≤d}≤
      c*(5*((∫x,w₁ x ∂μ₁)+(∫y,w₂ y ∂μ₂))+4*(|s|+d+1)*scatter+2*mesh n p A γ u):=by
  intro μ₁ μ₂ scatter h₁ h₂
  let g:=fun x:Vec p=>a*cut hi (x ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(x:Vec p):|g x|≤L:=by unfold g;rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap
  let Q:=rowTilt P g gm cap
  have law(i:ℕ):(sample P i).tilted (fun x=>∑l,a*cut hi (x l ℓ))=sample Q i:=sample_tilt_eq P g gm cap _
  let b:=s/(2*sqrt n)
  let ε:=mesh n p A γ u
  let v {i:ℕ} (w:Rows i p→ℝ) (x:Rows i p):=5*w x+2*(|s|+d+1)*(squareHalf n j x)^2
  let E {i l:ℕ} (w:Rows i p→ℝ):Set (Rows i p×Rows l p):=
      {z| |adjusted n b j f z.1+adjusted n b j f z.2-s|≤v w z.1}
  have cn:=cp.le
  have price {i l:ℕ} [NeZero i] (sm:i≤n) (big:n≤3*i) (ol:n≤3*l) (sz:l≤n)
      (w:Rows i p→ℝ) (wm:Measurable w) (wi:Integrable w (sample Q i)) (wn:∀x,0≤w x):
      ((sample Q i).prod (sample Q l)).real (E (l:=l) w)≤c*(5*(∫x,w x ∂sample Q i)+2*(|s|+d+1)*scatter+ε):=by
    have sq:=first_half_scatter (n:=n) P data hp acap ℓ j sm big
    change Integrable (fun x=>(squareHalf n j x)^2) ((sample P i).tilted _) ∧ _ at sq
    rw [law i] at sq
    have vm:Measurable (v w):=by unfold v squareHalf;fun_prop
    have vi:Integrable (v w) (sample Q i):=(wi.const_mul _).add (sq.1.const_mul _)
    have vn(x):0≤v w x:=add_nonneg (mul_nonneg (by norm_num) (wn _)) (mul_nonneg (by positivity) (sq_nonneg _))
    have zm:Measurable (fun x:Rows i p=>s-adjusted n b j f x):=measurable_const.sub (adjusted_meas n b j sc.meas)
    have q:=ac (m:=l) (sample Q i) P j g gm cap gap ol sz f sc b (fun x=>s-adjusted n b j f x) (v w) zm vm vi vn
    have id(z:Rows i p×Rows l p):adjusted n b j f z.2-(s-adjusted n b j f z.1)=
         adjusted n b j f z.1+adjusted n b j f z.2-s:=by change _ -(_-_) =_;change adjusted n b j f z.2-(_-_) =_;ring
    change ((sample Q i).prod (sample Q l)).real {z | |adjusted n b j f z.2-(s-adjusted n b j f z.1)|≤v w z.1}≤c*((∫x,v w x ∂sample Q i)+ε) at q
    simp_rw [id] at q
    change ((sample Q i).prod (sample Q l)).real (E w)≤c*((∫x,v w x ∂sample Q i)+ε) at q
    apply q.trans (mul_le_mul_of_nonneg_left (add_le_add_right _ _) cn)
    change (∫x,5*w x+2*(|s|+d+1)*(squareHalf n j x)^2 ∂sample Q i)≤_
    rw [integral_add (wi.const_mul 5) (sq.1.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left sq.2 (by positivity)) _
  have f₁:μ₁=sample Q k:=law k
  have f₂:μ₂=sample Q m:=law m
  rw [f₁] at h₁ ⊢;rw [f₂] at h₂ ⊢
  have e₁:=price (l:=m) (show k≤n by omega) bal₁ bal₂ (by omega) w₁ wm₁ h₁ wn₁
  have e₂:=price (l:=k) (show m≤n by omega) bal₂ bal₁ (by omega) w₂ wm₂ h₂ wn₂
  have eM:MeasurableSet (E (l:=k) w₂):=by
    have:=sc.meas;unfold E v adjusted tangentHalf tangentValue squareHalf shift;apply measurableSet_le <;> fun_prop
  have flip:((sample Q k).prod (sample Q m)).real (Prod.swap ⁻¹' (E (l:=k) w₂))=
      ((sample Q m).prod (sample Q k)).real (E (l:=k) w₂):=
    Measure.measurePreserving_swap.measureReal_preimage eM.nullMeasurableSet
  have sub:{z:Rows k p×Rows m p| changed n f s j (Fin.append z.1 z.2) ∧ w₁ z.1+w₂ z.2≤d}
      ⊆E w₁∪Prod.swap ⁻¹' (E w₂):=by
    rintro ⟨x,y⟩ ⟨hc,cp⟩
    rcases (flip_column sizes x y j (v1 x) (v2 y) cp hc).2 with ha|hb
    · exact Or.inl ha
    · apply Or.inr;change |adjusted n b j f y+adjusted n b j f x-s|≤_
      rwa [add_comm]
  apply (measureReal_mono sub).trans ((measureReal_union_le _ _).trans _)
  rw [flip]
  apply (add_le_add e₁ e₂).trans_eq;dsimp only [ε];ring
theorem flip_observed {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n] [NeZero p] {f:Vec p→ℝ}
    (sizes:n=k+m) (bal₁:n≤3*k) (bal₂:n≤3*m)
    (P:ProbabilityMeasure (Vec p)) {M κ K L a hi:ℝ}
    (sc:Score P f A) (data:dataClass P M κ K) (ℓ j:Fin p) (hp:0≤hi) (acap:|a| *hi≤L)
    {s d u γ c:ℝ} (dn:0≤d) (cp:0<c) (ac:Strip L u γ A c) (gap:projectedGap P 1 u γ)
    (w₁:Rows k p→ℝ) (w₂:Rows m p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x)
    (g1:Guard n A γ u s f w₁) (g2:Guard n A γ u s f w₂):
    let τ:=(sample P (k+m)).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₂:=(sample P m).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let W:=fun x:Rows (k+m) p=>w₁ (halves k m x).1+w₂ (halves k m x).2
    let scatter:=6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a| *((M+2)/2))^2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    τ.real {x| changed n f s j x ∧ W x≤d}≤
      c*(6*((∫x,w₁ x ∂μ₁)+(∫y,w₂ y ∂μ₂))+4*(|s|+d+1)*scatter):=by
  intro τ μ₁ μ₂ W scatter wi₁ wi₂
  let g:=fun x:Vec p=>a*cut hi (x ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(x:Vec p):|g x|≤L:=by unfold g;rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap
  let Q:=rowTilt P g gm cap
  have law(i:ℕ):(sample P i).tilted (fun x=>∑l,a*cut hi (x l ℓ))=sample Q i:=sample_tilt_eq P g gm cap _
  let E:Set (Rows k p×Rows m p):={z| changed n f s j (Fin.append z.1 z.2) ∧ w₁ z.1+w₂ z.2≤d}
  have app:Measurable (fun z:Rows k p×Rows m p=>Fin.append z.1 z.2):=by
    apply measurable_pi_lambda;intro i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.append_left] using (measurable_pi_apply j).comp (measurable_fst (β:=Rows m p))
    · simpa only [Fin.append_right] using (measurable_pi_apply j).comp (measurable_snd (α:=Rows k p))
  have ve:=((wm₁.comp measurable_fst).add (wm₂.comp measurable_snd))
  have em:MeasurableSet E:=((changed_meas sc.meas s j).preimage app).inter (measurableSet_le ve measurable_const)
  have eq:{x:Rows (k+m) p | changed n f s j x ∧ W x≤d}=(halves k m) ⁻¹' E:=by
    ext x;change _↔ changed n f s j (Fin.append (halves k m x).1 (halves k m x).2) ∧ _;rw [recover_halves];rfl
  have cut:MeasurePreserving (halves (α:=Vec p) k m) τ (μ₁.prod μ₂):=by
    dsimp only [τ,μ₁,μ₂];rw [law,law,law];exact iid_halves_preserving Q k m
  rw [eq,cut.measureReal_preimage em.nullMeasurableSet]
  have h:=flip_joined (s:=s) sizes bal₁ bal₂ P sc data ℓ j hp acap dn cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂
    g1.square g2.square wi₁ wi₂
  haveI:IsProbabilityMeasure μ₁:=by unfold μ₁;rw [law];infer_instance
  haveI:IsProbabilityMeasure μ₂:=by unfold μ₂;rw [law];infer_instance
  have a₁:=integral_mono (integrable_const (mesh n p A γ u)) wi₁ (fun x=>(g1 x).2)
  have a₂:=integral_mono (integrable_const (mesh n p A γ u)) wi₂ (fun x=>(g2 x).2)
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at a₁ a₂
  refine h.trans (mul_le_mul_of_nonneg_left ?_ cp.le)
  change 5*((∫x,w₁ x ∂μ₁)+(∫y,w₂ y ∂μ₂))+4*(|s|+d+1)*scatter+2*mesh n p A γ u≤_
  linarith only [a₁,a₂]

end OrdinaryWildThreeHalves.EvenFit.Moving
