import SelfNormalized.Section821Joined
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def Guard (n:ℕ) (A γ u s:ℝ) (f:Vec p→ℝ) (w:Rows m p→ℝ):Prop:=
    ∀x, (1+|s|)*(shift n f x)^2 ≤ w x ∧ mesh n p A γ u≤w x

theorem Guard.square {γ s:ℝ} {w:Rows m p→ℝ}
    (g:Guard n A γ u s f w) (x:Rows m p):(shift n f x)^2 ≤ w x:=
  (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))).trans (g x).1

theorem shift_meas (n:ℕ) (fm:Measurable f):
    Measurable (shift (m:=m) n f):=by unfold shift;fun_prop

theorem observed {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n] [NeZero p] {f:Vec p→ℝ}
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
    τ.real {x| |column x j+shift n f x-s|≤W x ∧ W x≤d}≤
      c*(6*((∫x,w₁ x ∂μ₁)+(∫y,w₂ y ∂μ₂))+4*(|s|+d+1)*scatter):=by
  intro τ μ₁ μ₂ W scatter wi₁ wi₂
  let g:=fun x:Vec p=>a*cut hi (x ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(x:Vec p):|g x|≤L:=by unfold g;rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap
  let Q:=rowTilt P g gm cap
  have law(i:ℕ):(sample P i).tilted (fun x=>∑l,a*cut hi (x l ℓ))=sample Q i:=sample_tilt_eq P g gm cap _
  let E:Set (Rows k p×Rows m p):={z| |column (Fin.append z.1 z.2) j+shift n f (Fin.append z.1 z.2)-s|≤w₁ z.1+w₂ z.2 ∧ w₁ z.1+w₂ z.2≤d}
  have app:Measurable (fun z:Rows k p×Rows m p=>Fin.append z.1 z.2):=by
    apply measurable_pi_lambda;intro i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.append_left] using (measurable_pi_apply j).comp (measurable_fst (β:=Rows m p))
    · simpa only [Fin.append_right] using (measurable_pi_apply j).comp (measurable_snd (α:=Rows k p))
  have ve:=((wm₁.comp measurable_fst).add (wm₂.comp measurable_snd))
  have cm:Measurable (fun x:Rows (k+m) p=>column x j+shift n f x):=by have:=sc.meas;unfold column shift;fun_prop
  have em:MeasurableSet E:=(measurableSet_le ((cm.comp app).sub_const s).abs ve).inter (measurableSet_le ve measurable_const)
  have eq:{x:Rows (k+m) p | |column x j+shift n f x-s|≤W x ∧ W x≤d}=(halves k m) ⁻¹' E:=by
    ext x;change _↔ |column (Fin.append (halves k m x).1 (halves k m x).2) j+shift n f (Fin.append (halves k m x).1 (halves k m x).2)-s|≤_ ∧ _;rw [recover_halves];rfl
  have cut:MeasurePreserving (halves (α:=Vec p) k m) τ (μ₁.prod μ₂):=by
    dsimp only [τ,μ₁,μ₂];rw [law,law,law];exact iid_halves_preserving Q k m
  rw [eq,cut.measureReal_preimage em.nullMeasurableSet]
  have h:=joined (s:=s) sizes bal₁ bal₂ P sc data ℓ j hp acap dn cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂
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
