import Theorem43SingleSigns

/-!
# Ordinary single wild bootstrap for the absolute maximum

The main results of this file concern random intervals, restoration of
discarded columns and reduction of coverage to a conditional rank.
All constants in these results are chosen before n, p and the row law.
The ordinary full-sample procedure itself is unchanged.

Write D = 1 + log n + log p and r² = D³/n. The symbol R denotes the
function SelfNormalized.WildCube.relaxed. All cutoffs are left quantiles.

* absolute gives an O(d + r²) interval bound for random widths of mean
  at most d in Gaussian rank units under the indicated row laws.
* lost_strip treats the full sample fraction of omitted columns at O(r²).
* fine_band reduces the simultaneous design and Fourier exception to O(r²).
* uniform_restoration controls the change in the fitted-minus-Gaussian
  discrepancy at all central radii with one exceptional probability O(r²).
* endpoints controls both recomputed cutoffs on one event of cost O(R).
* retained_sandwich gives both coverage inequalities with a random
  correction of mean O(r²) and an additional error of order R.
* integrated_restoration bounds the L¹ effect on coverage of restoring
  all omitted columns by C R over the entire central interval.

These conclusions still require an estimate for the distribution of the
retained rank to obtain uniform second-order coverage for the full class.
-/

/-! ## 1. Cramér gap under bounded changes of measure -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open scoped ComplexConjugate

/-- Uniform gap for a measurable phase after any bounded row tilt. -/
theorem phase_tilt {Ω:Type*} [MeasurableSpace Ω] (P:ProbabilityMeasure Ω)
    {L ρ:ℝ} (r0:0≤ρ) (g:Ω→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤L)
    (f:Ω→ℝ) (fm:Measurable f)
    (gap:‖SelfNormalized.Cramer.phi (P:Measure Ω) f‖≤ρ):
    ‖SelfNormalized.Cramer.phi (rowTilt P g gm cap:Measure Ω) f‖ ≤
      1-exp (-2*L)*(1-ρ)/2:=by
  let Q:=rowTilt P g gm cap
  let Y:=fun x=>Complex.exp ((f x:ℂ)*Complex.I)
  let z:=∫x,Y x ∂(Q:Measure Ω)
  have yn(x):‖Y x‖=1:=Complex.norm_exp_ofReal_mul_I _
  have yi(T:ProbabilityMeasure Ω):Integrable Y (T:Measure Ω):=by
    apply (integrable_const (1:ℝ)).mono' (show Measurable Y by unfold Y;fun_prop).aestronglyMeasurable
    exact ae_of_all _ (fun x=>(yn x).le)
  have zn:‖z‖≤1:=by
    apply (norm_integral_le_integral_norm Y).trans
    simp [yn]
  let F:=fun x=>1-(Y x*conj z).re
  have fn(x):0≤F x:=by
    apply sub_nonneg.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,yn,one_mul, RCLike.norm_conj];exact zn
  have fi(T:ProbabilityMeasure Ω):Integrable F (T:Measure Ω):=
    (integrable_const _).sub ((yi T).mul_const (conj z)).re
  have val(T:ProbabilityMeasure Ω):
      (∫x,F x ∂(T:Measure Ω))=1-((∫x,Y x ∂(T:Measure Ω))*conj z).re:=by
    have i:Integrable (fun x=>Y x*conj z) (T:Measure Ω):=(yi T).mul_const _
    dsimp only [F]
    have ir:Integrable (fun x=>(Y x*conj z).re) (T:Measure Ω):=i.re
    rw [integral_sub (integrable_const (1:ℝ)) ir,integral_const]
    have r:(∫x,(Y x*conj z).re ∂(T:Measure Ω))=(∫x,Y x*conj z ∂(T:Measure Ω)).re:=integral_re i
    rw [r,integral_mul_const];simp
  have lower:1-ρ≤∫x,F x ∂(P:Measure Ω):=by
    rw [val];apply sub_le_sub_left
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_mul gap zn (norm_nonneg _) r0).trans_eq (mul_one _)
  have qval:(∫x,F x ∂(Q:Measure Ω))=1-‖z‖^2:=by
    rw [val];change 1-(z*conj z).re=_
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have rev(x):|(-g) x|≤L:=by simpa using cap x
  have back:=tilted_expectation_bound Q gm.neg rev (fi Q) fn
  have gi:=int_bdd (P:Measure Ω) gm.exp (V:=exp L) (fun x=>by
    rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap x)))
  have id:(rowTilt Q (-g) gm.neg rev:Measure Ω)=(P:Measure Ω):=tilted_neg_same gi
  change (∫x,F x ∂(rowTilt Q (-g) gm.neg rev:Measure Ω))≤exp (2*L)*(∫x,F x ∂(Q:Measure Ω)) at back
  rw [id,qval] at back
  have h:=mul_le_mul_of_nonneg_left (lower.trans back) (exp_nonneg (-2*L))
  rw [←mul_assoc,←exp_add,show -2*L+2*L=0 by ring,exp_zero,one_mul] at h
  change ‖z‖≤_
  nlinarith only [h,sq_nonneg (1-‖z‖)]

/-- Only singleton projections of the pair (X, X²−1) are used. -/
theorem tangent_gap {p:ℕ} (P:ProbabilityMeasure (Vec p)) {u ρ L:ℝ} (u0:0<u) (r0:0≤ρ)
    (gap:projectedGap P 1 u ρ) (j:Fin p) (g:Vec p→ℝ) (gm:Measurable g)
    (cap:∀x,|g x|≤L) (b t:ℝ) (ht:u≤|t|):
    ‖SelfNormalized.Cramer.phi (rowTilt P g gm cap:Measure (Vec p))
      (fun y=>t*tangentValue b (y j))‖≤1-exp (-2*L)*(1-ρ)/2:=by
  apply phase_tilt P r0 g gm cap _ (by unfold tangentValue;fun_prop)
  have s:=pow_le_pow_left₀ u0.le ht 2
  rw [sq_abs] at s
  have h:=gap {j} (Finset.singleton_nonempty _) (by simp) (fun _=>t) (fun _=> -t*b)
    (by simp only [Finset.sum_singleton];exact s.trans (le_add_of_nonneg_right (sq_nonneg _)))
  unfold SelfNormalized.Cramer.phi
  apply le_trans _ h
  apply le_of_eq;congr 1
  apply integral_congr_ae;filter_upwards with x
  simp only [Finset.sum_singleton,tangentValue];congr 1;push_cast;ring

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 2. Short intervals on the complementary group of rows -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

/-- An interval on one group of rows can have a random center and radius
chosen by the other group. The same constant works for all tangent slopes. -/
def Intervals (L u ρ C:ℝ):Prop:=
  ∀{Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {m n p:ℕ} [NeZero n] (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    (g:Vec p→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤L),projectedGap P 1 u ρ→
    n≤3*m→∀(b:ℝ) (z w:Ω→ℝ), Measurable z→Measurable w→Integrable w μ→(∀x,0≤w x)→
    let Q:=rowTilt P g gm cap
    (μ.prod (sample Q m)).real {a| |genericHalf n b (fun x=>x j) a.2-z a.1|≤w a.1}≤
       C*((∫x,w x ∂μ)+3/n)

theorem intervals {L u ρ:ℝ} (ln:0≤L) (up:0<u) (r0:0≤ρ) (r1:ρ<1):
    ∃ C:ℝ, 0<C ∧ Intervals L u ρ C:=by
  let σ:=1-exp (-2*L)*(1-ρ)/2
  have sn:0≤σ:=by
    have ee:exp (-2*L)≤1:=exp_le_one_iff.mpr (by linarith)
    have h:=mul_le_of_le_one_right (exp_nonneg (-2*L)) (show 1-ρ≤1 by linarith)
    dsimp only [σ];linarith
  have su:σ<1:=sub_lt_self _ (div_pos (mul_pos (exp_pos _) (sub_pos.mpr r1)) (by norm_num))
  obtain ⟨C,cp,strip⟩:=SelfNormalized.ShortBand.short_half_strip.{0} up sn su
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ m n p _ P j g gm cap gap bal b z w cm wm wi wn Q
  have hn:0<n:=Nat.pos_of_ne_zero (NeZero.ne _)
  have hm:0<m:=by omega
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have cb:(n:ℝ)≤3*(m:ℝ):=by exact_mod_cast bal
  let τ:=sample Q m
  let Y:=genericHalf (m:=m) n b (fun x:Vec p=>x j)
  let ε:ℝ:=3/n
  let f:=fun x:Vec p=>tangentValue b (x j)
  let h:ℝ:=1/sqrt n
  let R:=max (2*u) (log (m:ℝ)/(4*ε*sqrt m))
  have ep:0<ε:=by dsimp [ε];positivity
  have fm:Measurable f:=by unfold f tangentValue;fun_prop
  have scale:1/2≤h*sqrt m:=by
    rw [show h*sqrt m=sqrt m/sqrt n by dsimp [h];ring]
    apply (le_div_iff₀ (by positivity)).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt np.le,sq_sqrt mp.le];linarith
  have ok:SelfNormalized.ShortBand.Adequate m R ε:=by
    refine ⟨?_,?_⟩
    · dsimp only [ε];rw [←one_div];apply (div_le_div_iff₀ mp np).mpr;linarith
    · have x:log (m:ℝ)/(4*ε*sqrt m)≤R:=le_max_right ..
      exact ((div_le_iff₀ (by positivity)).mp x).trans_eq (by ring)
  have cf(t:ℝ)(ht:u≤|t|)(_ :|t|≤R):
      ‖SelfNormalized.Cramer.phi (Q:Measure (Vec p)) (fun y=>t*f y)‖≤σ:=
    tangent_gap P up r0 gap j g gm cap b t ht
  have sc:=strip (Q:Measure (Vec p)) f fm m hm scale (le_max_left ..) ok cf
  have tc(a d:ℝ)(dn:0≤d):τ {y| |Y y-a|≤d}≤ENNReal.ofReal (C*d+C*ε):=by
    have bound:=sc a d dn
    have id(y:Rows m p):Y y=h*∑i,f (y i):=by dsimp [Y,genericHalf,h,f];ring
    simp_rw [id]
    rw [mul_add] at bound
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal bound)
  have ym:Measurable Y:=by unfold Y genericHalf tangentValue;fun_prop
  have e:=half_strip μ τ (fun x=> -z x) Y w 0 C (C*ε) cm.neg ym wm wi wn cp.le (mul_nonneg cp.le ep.le) tc
  have eq:{a:Ω×Rows m p| |(-z a.1)+Y a.2-0|≤w a.1}={a| |Y a.2-z a.1|≤w a.1}:=by
    ext a;change |(-z a.1)+Y a.2-0|≤_ ↔ |Y a.2-z a.1|≤_;rw [sub_zero,add_comm,sub_eq_add_neg]
  rw [eq] at e
  change (μ.prod τ).real _≤C*((∫x,w x ∂μ)+ε)
  rw [mul_add]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg cp.le (integral_nonneg wn)) (mul_nonneg cp.le ep.le)) e

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 3. Reassembling the numerator and random denominator -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

theorem fine_joined_tilted_crossing {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n]
    (sizes:n=k+m) (bal₁:n≤3*k) (bal₂:n≤3*m)
    (P:ProbabilityMeasure (Vec p)) {M κ K L a hi:ℝ}
    (data:dataClass P M κ K) (ℓ j:Fin p) (hp:0≤hi) (acap:|a| *hi≤L)
    {s d u γ c:ℝ} (dn:0≤d) (cp:0<c) (ac:Intervals L u γ c) (gap:projectedGap P 1 u γ)
    (w₁:Rows k p→ℝ) (w₂:Rows m p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x):
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₂:=(sample P m).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let scatter:=6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a| *((M+2)/2))^2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    (μ₁.prod μ₂).real {z| |column (Fin.append z.1 z.2) j-s|≤w₁ z.1+w₂ z.2 ∧ w₁ z.1+w₂ z.2≤d}≤
      c*(3*((∫x,w₁ x ∂μ₁)+(∫y,w₂ y ∂μ₂))+4*(|s|+d)*scatter+6/n):=by
  intro μ₁ μ₂ scatter h₁ h₂
  let g:=fun x:Vec p=>a*cut hi (x ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(x:Vec p):|g x|≤L:=by unfold g;rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap
  let Q:=rowTilt P g gm cap
  have law(i:ℕ):(sample P i).tilted (fun x=>∑l,a*cut hi (x l ℓ))=sample Q i:=sample_tilt_eq P g gm cap _
  let b:=s/(2*sqrt n)
  let ε:ℝ:=3/n
  let v {i:ℕ} (w:Rows i p→ℝ) (x:Rows i p):=3*w x+2*(|s|+d)*(squareHalf n j x)^2
  let E {i l:ℕ} (w:Rows i p→ℝ):Set (Rows i p×Rows l p):=
      {z| |tangentHalf n b j z.1+tangentHalf n b j z.2-s|≤v w z.1}
  have cn:=cp.le
  have price {i l:ℕ} [NeZero i] (sm:i≤n) (big:n≤3*i) (ol:n≤3*l)
      (w:Rows i p→ℝ) (wm:Measurable w) (wi:Integrable w (sample Q i)) (wn:∀x,0≤w x):
      ((sample Q i).prod (sample Q l)).real (E (l:=l) w)≤c*(3*(∫x,w x ∂sample Q i)+2*(|s|+d)*scatter+ε):=by
    have sq:=first_half_scatter (n:=n) P data hp acap ℓ j sm big
    change Integrable (fun x=>(squareHalf n j x)^2) ((sample P i).tilted _) ∧ _ at sq
    rw [law i] at sq
    have vm:Measurable (v w):=by unfold v squareHalf;fun_prop
    have vi:Integrable (v w) (sample Q i):=(wi.const_mul _).add (sq.1.const_mul _)
    have vn(x):0≤v w x:=add_nonneg (mul_nonneg (by norm_num) (wn _)) (mul_nonneg (by positivity) (sq_nonneg _))
    have zm:Measurable (fun x:Rows i p=>s-tangentHalf n b j x):=by unfold tangentHalf tangentValue;fun_prop
    have q:=ac (m:=l) (sample Q i) P j g gm cap gap ol b (fun x=>s-tangentHalf n b j x) (v w) zm vm vi vn
    have id(z:Rows i p×Rows l p):genericHalf n b (fun u=>u j) z.2-(s-tangentHalf n b j z.1)=
         tangentHalf n b j z.1+tangentHalf n b j z.2-s:=by change _ -(_-_) =_;change tangentHalf n b j z.2-(_-_) =_;ring
    change ((sample Q i).prod (sample Q l)).real {z | |genericHalf n b (fun u:Vec p=>u j) z.2-(s-tangentHalf n b j z.1)|≤v w z.1}≤c*((∫x,v w x ∂sample Q i)+ε) at q
    simp_rw [id] at q
    change ((sample Q i).prod (sample Q l)).real (E w)≤c*((∫x,v w x ∂sample Q i)+ε) at q
    apply q.trans (mul_le_mul_of_nonneg_left (add_le_add_right _ _) cn)
    change (∫x,3*w x+2*(|s|+d)*(squareHalf n j x)^2 ∂sample Q i)≤_
    rw [integral_add (wi.const_mul 3) (sq.1.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left sq.2 (by positivity)) _
  have f₁:μ₁=sample Q k:=law k
  have f₂:μ₂=sample Q m:=law m
  rw [f₁] at h₁ ⊢;rw [f₂] at h₂ ⊢
  have e₁:=price (l:=m) (show k≤n by omega) bal₁ bal₂ w₁ wm₁ h₁ wn₁
  have e₂:=price (l:=k) (show m≤n by omega) bal₂ bal₁ w₂ wm₂ h₂ wn₂
  have eM:MeasurableSet (E (l:=k) w₂):=by
    unfold E v tangentHalf tangentValue squareHalf;apply measurableSet_le <;> fun_prop
  have flip:((sample Q k).prod (sample Q m)).real (Prod.swap ⁻¹' (E (l:=k) w₂))=
      ((sample Q m).prod (sample Q k)).real (E (l:=k) w₂):=
    Measure.measurePreserving_swap.measureReal_preimage eM.nullMeasurableSet
  have sub:{z:Rows k p×Rows m p| |column (Fin.append z.1 z.2) j-s|≤w₁ z.1+w₂ z.2 ∧ w₁ z.1+w₂ z.2≤d}
      ⊆E w₁∪Prod.swap ⁻¹' (E w₂):=by
    rintro ⟨x,y⟩ ⟨hc,cp⟩
    rcases joined_column_strip sizes x y j (add_nonneg (wn₁ x) (wn₂ y)) cp hc with ha|hb
    · exact Or.inl ha
    · apply Or.inr;change |tangentHalf n b j y+tangentHalf n b j x-s|≤_
      rwa [add_comm]
  apply (measureReal_mono sub).trans ((measureReal_union_le _ _).trans _)
  rw [flip]
  apply (add_le_add e₁ e₂).trans_eq;dsimp only [ε];ring

theorem fine_observed_same_data_crossing {k m n p:ℕ} [NeZero k] [NeZero m] [NeZero n]
    (sizes:n=k+m) (bal₁:n≤3*k) (bal₂:n≤3*m)
    (P:ProbabilityMeasure (Vec p)) {M κ K L a hi:ℝ}
    (data:dataClass P M κ K) (ℓ j:Fin p) (hp:0≤hi) (acap:|a| *hi≤L)
    {s d u γ c:ℝ} (dn:0≤d) (cp:0<c) (ac:Intervals L u γ c) (gap:projectedGap P 1 u γ)
    (w₁:Rows k p→ℝ) (w₂:Rows m p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x):
    let τ:=(sample P (k+m)).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let μ₂:=(sample P m).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let W:=fun x:Rows (k+m) p=>w₁ (halves k m x).1+w₂ (halves k m x).2
    let scatter:=6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a| *((M+2)/2))^2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    τ.real {x| |column x j-s|≤W x ∧ W x≤d}≤
      c*(3*((∫x,w₁ x ∂μ₁)+(∫y,w₂ y ∂μ₂))+4*(|s|+d)*scatter+6/n):=by
  intro τ μ₁ μ₂ W scatter wi₁ wi₂
  let g:=fun x:Vec p=>a*cut hi (x ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap(x:Vec p):|g x|≤L:=by unfold g;rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)).trans acap
  let Q:=rowTilt P g gm cap
  have law(i:ℕ):(sample P i).tilted (fun x=>∑l,a*cut hi (x l ℓ))=sample Q i:=sample_tilt_eq P g gm cap _
  let E:Set (Rows k p×Rows m p):={z| |column (Fin.append z.1 z.2) j-s|≤w₁ z.1+w₂ z.2 ∧ w₁ z.1+w₂ z.2≤d}
  have app:Measurable (fun z:Rows k p×Rows m p=>Fin.append z.1 z.2):=by
    apply measurable_pi_lambda;intro i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.append_left] using (measurable_pi_apply j).comp (measurable_fst (β:=Rows m p))
    · simpa only [Fin.append_right] using (measurable_pi_apply j).comp (measurable_snd (α:=Rows k p))
  have ve:=((wm₁.comp measurable_fst).add (wm₂.comp measurable_snd))
  have cm:Measurable (fun x:Rows (k+m) p=>column x j):=by unfold column;fun_prop
  have em:MeasurableSet E:=(measurableSet_le ((cm.comp app).sub_const s).abs ve).inter (measurableSet_le ve measurable_const)
  have eq:{x:Rows (k+m) p | |column x j-s|≤W x ∧ W x≤d}=(halves k m) ⁻¹' E:=by
    ext x;change _↔ |column (Fin.append (halves k m x).1 (halves k m x).2) j-s|≤_ ∧ _;rw [recover_halves];rfl
  have cut:MeasurePreserving (halves (α:=Vec p) k m) τ (μ₁.prod μ₂):=by
    dsimp only [τ,μ₁,μ₂];rw [law,law,law];exact iid_halves_preserving Q k m
  rw [eq,cut.measureReal_preimage em.nullMeasurableSet]
  exact fine_joined_tilted_crossing sizes bal₁ bal₂ P data ℓ j hp acap dn cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 4. Change of measure with a second-order lower-tail bound -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

theorem lower_square {n p:ℕ} [NeZero n] (P:ProbabilityMeasure (Vec p)) {M κ K:ℝ}
    (data:dataClass P M κ K) (j:Fin p) {s:ℝ} (s2:2≤s) (range:4*(1+M)*s^6≤n) :
    (sample P n).real {x|coordinateEmpiricalSquare j x≤1-1/s^2}≤864*(1+M)*exp (-(s^2)/2)/n:=by
  let B:=1+M
  have mn:0≤M:=(integral_nonneg (μ:=(P:Measure (Vec p))) (fun x=>show 0≤x j^4 by positivity)).trans (data.1 j).2.2.2
  have b1:1≤B:=by dsimp [B];linarith
  have bp:0<B:=zero_lt_one.trans_le b1
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have sn:0<s:=by linarith
  let A:=(n:ℝ)/(4*B*s^4)
  have a:0<A:=by dsimp [A];positivity
  have sa:s^2≤A:=by
    apply (le_div_iff₀ (show 0<4*B*s^4 by positivity)).mpr
    exact (show s^2*(4*B*s^4)=4*(1+M)*s^6 by dsimp only [B];ring).le.trans range
  have l:(n:ℝ)≤4*B*A^3:=by
    have r:=pow_le_pow_left₀ (sq_nonneg s) sa 2
    rw [←pow_mul] at r
    have z:=mul_le_mul_of_nonneg_left r (show 0≤4*B*A by positivity)
    have eq:4*B*A*s^4=(n:ℝ):=by dsimp only [A];field_simp;ring
    rw [eq] at z;exact z.trans_eq (by ring)
  have expbg:A^3/216≤exp (A/2):=by
    have z:A/6≤exp (A/6):=(by linarith : A/6≤A/6+1).trans (Real.add_one_le_exp _)
    have k:=pow_le_pow_left₀ (show 0≤A/6 by positivity) z 3
    rw [show exp (A/6)^3=exp (A/2) by rw [←Real.exp_nat_mul];congr 1;push_cast;ring] at k
    exact (by ring : A^3/216=(A/6)^3).le.trans k
  have price:exp (-A)≤864*B*exp (-(s^2)/2)/n:=by
    have first:exp (-A)≤exp (-(s^2)/2)*exp (-(A/2)):=by rw [←Real.exp_add];exact exp_le_exp.mpr (by linarith only [sa])
    have factor:(n:ℝ)*exp (-(A/2))≤864*B:=by
      rw [Real.exp_neg,←div_eq_mul_inv];apply (div_le_iff₀ (exp_pos _)).mpr
      have z:=mul_le_mul_of_nonneg_left expbg (show 0≤864*B by positivity)
      exact l.trans ((by ring:4*B*A^3=864*B*(A^3/216)).le.trans z)
    apply first.trans ((le_div_iff₀ np).mpr _)
    convert mul_le_mul_of_nonneg_left factor (exp_nonneg (-(s^2)/2)) using 1 <;> ring
  have z:=lower_empirical_square (n:=n) P data j (show 0≤1/s^2 by positivity)
  have id:-(n:ℝ)*(1/s^2)^2/(4*(1+M))= -A:=by dsimp only [A,B];field_simp [sn.ne',show 1+M≠0 by positivity];ring_nf;simp
  rw [id] at z;exact z.trans price

theorem change_measure {M L Z0:ℝ} (Mn:0≤M) (_Zn:0≤Z0):∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → ∀(j:Fin p) {s h:ℝ},3≤s → s^3/sqrt n≤ρ → 0<h → (s/sqrt n)*h≤L → s*sqrt n/h^3≤Z0 →
    ∀(W:Rows n p→ℝ),Measurable W →
    let B:Set (Rows n p):={x| |column x j-s|≤W x ∧ W x≤1/s}
    let μ:=(sample P n).tilted (fun x=>∑i,(s/sqrt n)*cut h (x i j))
    (sample P n).real B≤C*exp (-(s^2)/2)*(μ.real B+1/n+n/(s*h^4)):=by
  obtain ⟨τ,V,τp,Vn,mills⟩:=observed_iid_coordinate_mills Mn
  let A:=4*(1+M)
  let ρ:=min (1/A) (min 1 (τ/16))
  let U:=exp (2+(M*Z0+(4+exp 1)*exp L*(1+M)))
  let LC:=864*(1+M)
  let H:=2*M*V*exp 3
  have Ap:0<A:=by dsimp only [A];positivity
  have A1:1≤A:=by dsimp only [A];linarith
  have Up:0<U:=exp_pos _
  have Ln:0≤LC:=by dsimp only [LC];positivity
  have Hn:0≤H:=by dsimp only [H];positivity
  have ρp:0<ρ:=by dsimp only [ρ];positivity
  refine ⟨ρ,U+LC+H,ρp,by positivity,?_⟩
  intro n p _ _ P κ K data j s h hs range hp lever bias W wm B μ
  let m:=sqrt (n:ℝ)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have mp:0<m:=sqrt_pos.mpr np
  have ms:m^2=(n:ℝ):=sq_sqrt np.le
  let t:=s-3/s
  have sp:0<s:=by linarith
  have s3:s^3≤m:=by apply (div_le_one mp).mp;exact range.trans ((min_le_right ..).trans (min_le_left ..))
  have sc:s^3/m≤1:=(div_le_one mp).mpr s3
  have s2nine:(3:ℝ)^2≤s^2:=pow_le_pow_left₀ (by norm_num) hs 2
  have st:t≤s:=by dsimp [t];linarith only [show 0≤3/s by positivity]
  have tlo:s/2≤t:=by dsimp only [t];rw [le_sub_iff_add_le,←le_sub_iff_add_le'];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
  have t1:1≤t:=(show 1≤s/2 by linarith only [hs]).trans tlo
  have tp:0<t:=zero_lt_one.trans_le t1
  have small:2*((1+t)^3/m)≤τ:=by
    have u:=pow_le_pow_left₀ (show 0≤1+t by positivity) (by linarith only [st,hs]:1+t≤2*s) 3
    have v:=div_le_div_of_nonneg_right u mp.le
    have eq:(2*s)^3/m=8*(s^3/m):=by ring
    have rc:s^3/m≤τ/16:=range.trans ((min_le_right ..).trans (min_le_right ..))
    rw [eq] at v;linarith only [v,rc]
  have n4:4≤n:=by
    have low:(3:ℝ)^3≤s^3:=pow_le_pow_left₀ (by norm_num) hs 3
    have m2:2≤m:=by linarith
    have z:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) m2 2
    rw [ms] at z;exact_mod_cast (show (4:ℝ)≤n by linarith)
  have scal:4*(1+M)*s^6≤n:=by
    have z:s^3/m≤1/A:=range.trans (min_le_left ..)
    have z':s^3≤m/A:=((div_le_iff₀ mp).mp z).trans_eq (by ring)
    have za:A*s^3≤m:=by rw [mul_comm];exact (le_div_iff₀ Ap).mp z'
    have y:=mul_le_mul za s3 (show 0≤s^3 by positivity) mp.le
    rw [←sq,ms] at y
    exact (by dsimp only [A];ring :4*(1+M)*s^6=A*s^3*s^3).le.trans y
  let E:Set (Rows n p):={x| x∈B ∧ (∀i,|x i j|≤h) ∧ 1-1/s^2≤coordinateEmpiricalSquare j x}
  let Small:Set (Rows n p):={x|coordinateEmpiricalSquare j x≤1-1/s^2}
  let Large:Set (Rows n p):={x| (∃i,h < |x i j|) ∧ t^2+2≤(column x j)^2}
  have meet:B⊆E∪Small∪Large:=by
    intro x hx;by_cases us:1-1/s^2≤coordinateEmpiricalSquare j x
    · by_cases good:∀i,|x i j|≤h
      · exact Or.inl (Or.inl ⟨hx,good,us⟩)
      · apply Or.inr;push_neg at good;refine ⟨good,?_⟩
        obtain ⟨cl,cap⟩:=hx
        have lo:s-1/s≤column x j:=by linarith only [(abs_le.mp cl).1,cap]
        have diff:0≤s-1/s:=by rw [sub_nonneg];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
        have a:=pow_le_pow_left₀ diff lo 2
        have id:(s-1/s)^2-(t^2+2)=(2*s^2-8)/s^2:=by dsimp only [t];field_simp;ring
        have goodd:0≤(2*s^2-8)/s^2:=div_nonneg (by nlinarith only [s2nine]) (sq_nonneg _)
        exact (by linarith only [id,goodd]:t^2+2≤(s-1/s)^2).trans a
    · exact Or.inl (Or.inr (le_of_not_ge us))
  let a:=s/m
  let c:=(4+exp 1)*exp L
  have g:(∫x:Rows n p,exp (∑i,(s/sqrt n)*cut h (x i j)) ∂sample P n)≤exp (s^2/2+(M*Z0+c*(1+M))):=by
    apply (cut_linear_mgf_general P data j hp (div_nonneg sp.le mp.le) lever).trans
    apply exp_le_exp.mpr
    have eq:(n:ℝ)*(a*(M/h^3)+a^2/2+c*a^3*(1+M))=M*(s*m/h^3)+s^2/2+c*(1+M)*(s^3/m):=by dsimp only [a];rw [←ms];field_simp;ring
    change _≤s^2/2+(M*Z0+c*(1+M));change (n:ℝ)*(a*(M/h^3)+a^2/2+c*a^3*(1+M))≤_
    rw [eq]
    have cpos:0≤c*(1+M):=by dsimp [c];positivity
    linarith only [mul_le_mul_of_nonneg_left bias Mn,mul_le_mul_of_nonneg_left sc cpos]
  have clean:(sample P n).real E≤U*exp (-(s^2)/2)*μ.real B:=weighted_clean_strip_from_mgf P j (by linarith) hp lever W wm g
  have floor:(sample P n).real Small≤LC*exp (-(s^2)/2)/n:=lower_square P data j (by linarith) scal
  have big:(sample P n).real Large≤H*exp (-(s^2)/2)*(n/(s*h^4)):=by
    have z:=high_observation_debit P data mills Vn j hp n4 t1 small
    have tail: exp (-(t^2)/2)≤exp 3*exp (-(s^2)/2):=by
      rw [←exp_add];apply exp_le_exp.mpr
      have eq:t^2=s^2-6+(3/s)^2:=by dsimp only [t];field_simp;ring
      linarith only [eq,sq_nonneg (3/s)]
    have inv:1/t≤2/s:=(div_le_div_iff₀ tp sp).mpr (by simpa only [one_mul,mul_comm (2:ℝ) t] using (div_le_iff₀ (by norm_num:0<(2:ℝ))).mp tlo)
    have wt:V*exp (-(t^2)/2)/t≤V*(exp 3*exp (-(s^2)/2))*(2/s):=by
      rw [div_eq_mul_one_div];exact mul_le_mul (mul_le_mul_of_nonneg_left tail Vn) inv (by positivity) (by positivity)
    have hc:0≤(n:ℝ)*(M/h^4):=by positivity
    apply z.trans ((mul_le_mul_of_nonneg_left wt hc).trans_eq _)
    dsimp only [H];field_simp;ring
  have sum:=((measureReal_mono (μ:=sample P n) meet).trans (measureReal_union_le ..)).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add clean floor)) big)
  apply sum.trans
  let f:=exp (-(s^2)/2)
  have c₁:U≤U+LC+H:=by linarith
  have c₂:LC≤U+LC+H:=by linarith
  have c₃:H≤U+LC+H:=by linarith
  have h₁:=mul_le_mul_of_nonneg_right c₁ (mul_nonneg (exp_nonneg (-(s^2)/2)) (show 0≤μ.real B from measureReal_nonneg))
  have h₂:=mul_le_mul_of_nonneg_right c₂ (show 0≤f/n by dsimp only [f];positivity)
  have h₃:=mul_le_mul_of_nonneg_right c₃ (show 0≤f*(n/(s*h^4)) by dsimp only [f];positivity)
  change U*f*μ.real B+LC*f/n+H*f*(n/(s*h^4))≤(U+LC+H)*f*(μ.real B+1/n+n/(s*h^4))
  change U*(f*μ.real B)≤(U+LC+H)*(f*μ.real B) at h₁
  convert add_le_add (add_le_add h₁ h₂) h₃ using 1 <;> ring

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 5. Large cutoff for a single coordinate -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

theorem high_column {M L Z0 u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (ln:0≤L) (Mn:0≤M) (Zn:0≤Z0):∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → projectedGap P 1 u γ → ∀(j:Fin p) {s H:ℝ},3≤s → s^3/sqrt (k+l:ℕ)≤ρ → 0<H → (s/sqrt (k+l:ℕ))*H≤L → s*sqrt (k+l:ℕ)/H^3≤Z0 →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) →
    let N:=k+l
    let a:=s/sqrt N
    let μ₁:=(sample P k).tilted (fun x=>∑i,a*cut H (x i j))
    let μ₂:=(sample P l).tilted (fun x=>∑i,a*cut H (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    Integrable w₁ μ₁ → Integrable w₂ μ₂ →
    (sample P N).real {x| |column x j-s|≤W x ∧ W x≤1/s} ≤
      C*exp (-(s^2)/2)*((∫x,w₁ x ∂μ₁)+(∫x,w₂ x ∂μ₂)+s^3/N+N/(s*H^4)):=by
  obtain ⟨r,C,rp,Cp,rel⟩:=change_measure (L:=L) Mn Zn
  obtain ⟨c,cp,ac⟩:=intervals ln up r0 r1
  let U:=6*exp (2*L)*(M+1)
  let V:=2*(exp (2*L)*((M+2)/2))^2
  let S:=U+V
  let F:=c*(3+8*S+6)+1
  have un:0≤U:=by dsimp only [U];positivity
  have vn:0≤V:=by dsimp only [V];positivity
  have sn:0≤S:=by dsimp only [S];positivity
  have Fp:0<F:=by dsimp only [F];positivity
  refine ⟨r,C*F,rp,mul_pos Cp Fp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ K data gap j s H hs range hpos lever bias w₁ w₂ wm₁ wm₂ wn₁ wn₂ N a μ₁ μ₂ W wi₁ wi₂
  let m:=sqrt (N:ℝ)
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have mp:0<m:=sqrt_pos.mpr np
  have ms:m^2=(N:ℝ):=sq_sqrt np.le
  have sp:0<s:=by linarith
  have s1:1≤s:=by linarith
  have s2:1≤s^2:=one_le_pow₀ s1
  have s3:1≤s^3:=one_le_pow₀ s1
  have lev:|a| * H≤L:=by rw [abs_of_nonneg (show 0≤a from (div_pos sp mp).le)];exact lever
  have den:0≤1/s:=by positivity
  have hp:0<H:=hpos
  have hm₁:Measurable (fun x:Rows N p=>(halves k l x).1):=measurable_pi_lambda _ (fun i=>measurable_pi_apply _)
  have hm₂:Measurable (fun x:Rows N p=>(halves k l x).2):=measurable_pi_lambda _ (fun i=>measurable_pi_apply _)
  have wm:Measurable W:=(wm₁.comp hm₁).add (wm₂.comp hm₂)
  let Q:=(sample P N).tilted (fun x=>∑i,a*cut H (x i j))
  let E:Set (Rows N p):={x| |column x j-s|≤W x ∧ W x≤1/s}
  have z:(sample P N).real E≤C*exp (-(s^2)/2)*(Q.real E+1/N+N/(s*H^4)):=
    rel P data j hs range hp lever bias W wm
  let ev:=(∫x,w₁ x ∂μ₁)+(∫x,w₂ x ∂μ₂)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  let scatter:=6*exp (2*L)*(M+1)/N+2*(exp (2*L)*|a| *((M+2)/2))^2
  have cost:Q.real E≤c*(3*ev+4*(|s|+1/s)*scatter+6/N):=
    fine_observed_same_data_crossing (n:=N) rfl bal₁ bal₂ P data j j hp.le lev den cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂
  have e1:1/s≤s:=(div_le_iff₀ sp).mpr (by nlinarith only [s2])
  have scat:scatter=(U+V*s^2)/N:=by
    dsimp only [scatter];rw [abs_of_nonneg (show 0≤a from (div_pos sp mp).le)]
    change U/(N:ℝ)+2*(exp (2*L)*(s/m)*((M+2)/2))^2=(U+V*s^2)/N
    rw [←ms];dsimp only [V];ring
  let d:=s^3/(N:ℝ)
  have dn:0≤d:=by dsimp only [d];positivity
  have dd:1/(N:ℝ)≤d:=div_le_div_of_nonneg_right s3 np.le
  have delta:4*(|s|+1/s)*scatter ≤8*S*d:=by
    rw [scat,abs_of_pos sp]
    have hi:U+V*s^2≤S*s^2:=by dsimp only [S];nlinarith only [mul_le_mul_of_nonneg_left s2 un]
    have z:=mul_le_mul (show 4*(s+1/s)≤4*(2*s) by linarith only [e1])
      (div_le_div_of_nonneg_right hi np.le) (by positivity) (by positivity)
    exact z.trans_eq (by dsimp only [d];ring)
  have total:Q.real E+1/N≤F*(ev+d):=by
    apply (add_le_add cost dd).trans
    have d6:6/(N:ℝ)≤6*d:=by rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left dd (by norm_num)
    apply (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (le_refl (3*ev+4*(|s|+1/s)*scatter)) d6) cp.le) d).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left delta (3*ev)) (6*d)) cp.le) (le_refl d)).trans
    dsimp only [F]
    nlinarith only [mul_nonneg cp.le dn,mul_nonneg cp.le en,mul_nonneg (mul_nonneg cp.le sn) en,en]
  have F1:1≤F:=by dsimp only [F];linarith only [mul_nonneg cp.le (show 0≤3+8*S+6 by positivity)]
  have large:(N:ℝ)/(s*H^4)≤F*(N/(s*H^4)):=le_mul_of_one_le_left (by positivity) F1
  have fin:Q.real E+1/N+N/(s*H^4)≤F*(ev+d+N/(s*H^4)):=(add_le_add total large).trans_eq (by ring)
  apply z.trans ((mul_le_mul_of_nonneg_left fin (mul_nonneg Cp.le (exp_nonneg _))).trans_eq _)
  dsimp only [d,ev];ring

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 6. Bounded cutoffs and the low-dimensional range -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

theorem low_column {M B u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Bn:0≤B):∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ K:ℝ},
    dataClass P M κ K → projectedGap P 1 u γ → ∀(j:Fin p) {s:ℝ},|s|≤B →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    let N:=k+l
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (sample P N).real {x| |column x j-s|≤W x ∧ W x≤1} ≤
      C*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)+1/N):=by
  obtain ⟨c,cp,ac⟩:=intervals (L:=0) (by norm_num) up r0 r1
  let V:=24*(B+1)*(M+1)+6
  let C:=c*(3+V)
  have Vn:0≤V:=by dsimp only [V];positivity
  have Cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,Cp,?_⟩
  intro k l p _ _ _ bg₁ bg₂ P κ K data gap j s cap w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂ N W
  let E:Set (Rows N p):={x| |column x j-s|≤W x∧W x≤1}
  let ev:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have law(i:ℕ):(sample P i).tilted (fun x=>∑j':Fin i,(0:ℝ)*cut 0 (x j' j))=sample P i:=by simp
  have q:=fine_observed_same_data_crossing (n:=N) rfl bg₁ bg₂ P data j j (le_refl (0:ℝ)) (a:=0) (s:=s) (L:=0)
    (by norm_num) (d:=1) zero_le_one cp ac gap w₁ w₂ wm₁ wm₂ wn₁ wn₂
  simp only [law,mul_zero,Finset.sum_const_zero,tilted_const,Real.exp_zero,one_mul,mul_one,abs_zero,zero_mul,zero_pow (by decide:2≠0),add_zero] at q
  have cost:(sample P N).real E≤c*(3*ev+4*(|s|+1)*(6*(M+1)/N)+6/N):=q wi₁ wi₂
  have sc:4*(|s|+1)*(6*(M+1)/(N:ℝ))+6/N≤V/N:=by
    apply (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right cap 1) (by norm_num: (0:ℝ)≤4)) (by positivity:0≤6*(M+1)/(N:ℝ))) _).trans_eq
    dsimp only [V];ring
  apply cost.trans
  change _≤c*(3+V)*(ev+1/N)
  rw [mul_assoc c,add_assoc (3*ev)]
  apply mul_le_mul_of_nonneg_left _ cp.le
  apply (add_le_add_left sc (3*ev)).trans
  rw [div_eq_mul_one_div V]
  have extra:0≤V*ev+3*(1/(N:ℝ)):=by positivity
  exact (le_add_of_nonneg_right extra).trans_eq (by ring)

theorem low_max {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K) (ep:0<η):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s:ℝ},s≤3 → η≤gaussianMaxCDF A s →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) → Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    let N:=k+l
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (sample P N).real {x| |score x-s|≤W x} ≤
      C*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)+1/N):=by
  have te:=tendsto_cdf_atBot (gaussianReal 0 1)
  obtain ⟨b,hb⟩:=(te.eventually (eventually_lt_nhds ep)).exists
  let B:=3+|b|
  have Bn:0≤B:=by dsimp only [B];positivity
  obtain ⟨C,cp,scalar⟩:=low_column up r0 r1 Mn Bn
  let G:=exp (((2:ℝ)^K-1)*(-log η))
  have gp:0<G:=exp_pos _
  have tp:0<normalTail 3:=by
    have cp:=normalTailConstant_pos
    exact (show 0<normalTailConstant*exp (-(3:ℝ)^2/2)/(1+3) by positivity).trans_le (normal_tail_lower (by norm_num))
  let P0:=G/normalTail 3
  have ppos:0<P0:=div_pos gp tp
  refine ⟨P0*C+1,by positivity,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data gap fac s su central w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂ N W
  have diag(j):(∑i,A j i*A j i)=1:=(fac j j).trans ((gaussian_class_from_data P data).1 j).2
  have lb:b≤s:=by
    have one:=central.trans (WildWinnerShift.gaussian_max_marginal_tail A diag s).1
    have c:(gaussianReal 0 1).real (Iic b)<η:=by simpa only [cdf_eq_real] using hb
    exact le_of_not_ge (fun h=>not_le_of_gt c (one.trans (measureReal_mono (Iic_subset_Iic.mpr h))))
  have cap:|s|≤B:=by
    dsimp only [B];exact abs_le.mpr ⟨by linarith only [neg_abs_le b,lb],by linarith only [su,abs_nonneg b]⟩
  have size:(p:ℝ)≤P0:=by
    have den:=central_gaussian_tail_budget P A data fac Kp ep central
    have tail:normalTail 3≤normalTail s:=measureReal_mono (Ioi_subset_Ioi su)
    exact (le_div_iff₀ tp).mpr ((mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg p)).trans den)
  let m:ℝ:=N
  let ev:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
  have en:0≤ev:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
  let E:=fun j:Fin p=>{x:Rows N p| |column x j-s|≤W x ∧ W x≤1}
  let Bad:Set (Rows N p):={x|1<W x}
  have sub:{x:Rows N p| |score x-s|≤W x}⊆(⋃j,E j)∪Bad:=by
    intro x close
    by_cases w:W x≤1
    · obtain ⟨j,_,eq⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p)) (column x)
      change score x=column x j at eq
      apply Or.inl;apply Set.mem_iUnion.mpr;refine ⟨j,?_,w⟩;rwa [←eq]
    · exact Or.inr (lt_of_not_ge w)
  have each(j):(sample P N).real (E j)≤C*(ev+1/m):=
    scalar bal₁ bal₂ P data gap j cap w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂
  have priced:=(measureReal_iUnion_fintype_le (μ:=sample P N) E).trans (sum_le_sum (s:=Finset.univ) fun j _=>each j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at priced
  have risk:(sample P N).real Bad≤ev:=by
    have z:=plain_width_risk P w₁ w₂ wi₁ wi₂ wn₁ wn₂ (show (0:ℝ)<1 by norm_num)
    simpa only [div_one] using z
  have nn:0≤1/m:=by dsimp only [m];positivity
  apply ((measureReal_mono sub).trans (measureReal_union_le ..)).trans ((add_le_add priced risk).trans _)
  change (p:ℝ)*(C*(ev+1/m))+ev≤(P0*C+1)*(ev+1/m)
  convert add_le_add (mul_le_mul_of_nonneg_right size (mul_nonneg cp.le (add_nonneg en nn))) (le_add_of_nonneg_right (a:=ev) nn) using 1;ring

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 7. Summing the Gaussian tail factors over the coordinates -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

theorem high_max {M K η L Z0 u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (ln:0≤L) (Mn:0≤M) (Zn:0≤Z0) (Kp:0<K) (ep:0<η):
    ∃ρ C:ℝ,0<ρ ∧ 0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d h:ℝ},3≤s → η≤gaussianMaxCDF A s → s^3/sqrt (k+l:ℕ)≤ρ →
    0<h → (s/sqrt (k+l:ℕ))*h≤L → s*sqrt (k+l:ℕ)/h^3≤Z0 → 0≤d →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) →
    let N:=k+l
    let τ:=fun m (j:Fin p)=>(sample P m).tilted (fun x=>∑i,(s/sqrt N)*cut h (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    (∀j, Integrable w₁ (τ k j) ∧ Integrable w₂ (τ l j) ∧
      (∫x,w₁ x ∂τ k j)+(∫x,w₂ x ∂τ l j)≤d) →
    Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    (sample P N).real {x| |score x-s|≤W x}
      ≤C*((1+sqrt (2*log p))*(d+s^3/N)+N/h^4) + s*((∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)):=by
  obtain ⟨ρ,C,rp,cp,scalar⟩:=high_column up r0 r1 ln Mn Zn
  let V:=centralSlabConstant K η
  let C':=sqrt (2*π)*V
  have Vp:0<V:=by
    dsimp only [V,centralSlabConstant]
    have h:=normalTailConstant_pos
    positivity
  have C'p:0<C':=by dsimp only [C'];positivity
  let G:=exp (((2:ℝ)^K-1)*(-log η))
  let H:=2*G/normalTailConstant
  have gp:0<G:=exp_pos _
  have hp:0<H:=div_pos (mul_pos (by norm_num) gp) normalTailConstant_pos
  refine ⟨ρ,C*(C'+H),rp,by positivity,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data gap fac s d h hs central range hpos lever bias dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ N τ W widths i₁ i₂
  let E:=fun j:Fin p=>{x:Rows N p| |column x j-s|≤W x ∧ W x≤1/s}
  have sub:{x:Rows N p| |score x-s|≤W x ∧ W x≤1/s}⊆⋃j,E j:=by
    rintro x ⟨close,cap⟩
    obtain ⟨j,_,eq⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p)) (column x)
    change score x=column x j at eq
    apply Set.mem_iUnion.mpr;refine ⟨j,?_,cap⟩;rwa [←eq]
  let z:=exp (-(s^2)/2)
  have zp:0<z:=exp_pos _
  have each(j): (sample P N).real (E j)≤C*z*(d+s^3/N+N/(s*h^4)):=by
    have h:=scalar bal₁ bal₂ P data gap j hs range hpos lever bias w₁ w₂ wm₁ wm₂ wn₁ wn₂ (widths j).1 (widths j).2.1
    apply h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right (widths j).2.2 _) _) (mul_nonneg cp.le zp.le))
  have zsum:=((measureReal_mono (μ:=sample P N) sub).trans (measureReal_iUnion_fintype_le E)).trans (sum_le_sum (s:=Finset.univ) fun j _=>each j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at zsum
  let D:=1+sqrt (2*log (p:ℝ))
  have dens:=central_gaussian_marginal_density P A data fac Kp ep central (le_refl s)
  rw [WildCountSupport.ScalarEdgeworth.density_closed] at dens
  have sqp:0<sqrt (2*π):=by positivity
  have g:(p:ℝ)*z≤C'*D:=by
    change (p:ℝ)*((sqrt (2*π))⁻¹*z)≤V*D at dens
    calc (p:ℝ)*z =sqrt (2*π)*((p:ℝ)*((sqrt (2*π))⁻¹*z)):=by field_simp
         _ ≤sqrt (2*π)*(V*D):=mul_le_mul_of_nonneg_left dens sqp.le
         _ =_:=by dsimp only [C'];ring
  have one:1≤s:=by linarith
  have sp:0<s:=by linarith
  let c:=normalTailConstant
  have cp0:0<c:=normalTailConstant_pos
  have mills:=normal_tail_lower sp.le
  have den:=central_gaussian_tail_budget P A data fac Kp ep central
  have price:(p:ℝ)*z/s≤H:=by
    have j: (p:ℝ)*(c*z/(1+s))≤G:=(mul_le_mul_of_nonneg_left mills (Nat.cast_nonneg _)).trans den
    have f:(p:ℝ)*(c*z)≤G*(1+s):=(div_le_iff₀ (by positivity)).mp (by rwa [mul_div_assoc])
    have e:((p:ℝ)*z/s)*c≤2*G:=by
      apply (le_of_mul_le_mul_right (a:=s) _ sp)
      calc (p*z/s)*c*s=(p:ℝ)*(c*z):=by field_simp;ring
           _ ≤G*(1+s):=f
           _ ≤_:=by nlinarith only [mul_le_mul_of_nonneg_left one gp.le]
    exact (le_div_iff₀ cp0).mpr e
  have pos:0≤C*(d+s^3/N):=by positivity
  have pos2:0≤C*(N/h^4):=by positivity
  have left:=mul_le_mul_of_nonneg_right g pos
  have right:=mul_le_mul_of_nonneg_right price pos2
  have high:(sample P N).real {x| |score x-s|≤W x ∧ W x≤1/s}≤
      C*(C'+H)*(D*(d+s^3/N)+N/h^4):=by
    apply zsum.trans
    have eq:(p:ℝ)*(C*z*(d+s^3/N+N/(s*h^4)))=(p*z)*(C*(d+s^3/N))+(p*z/s)*(C*(N/h^4)):=by field_simp;ring
    rw [eq];apply (add_le_add left right).trans
    have a:C'≤C'+H:=le_add_of_nonneg_right hp.le
    have b:H≤C'+H:=le_add_of_nonneg_left C'p.le
    have dpos:0≤D:=by dsimp only [D];positivity
    calc (C'*D)*(C*(d+s^3/N))+H*(C*(N/h^4))≤((C'+H)*D)*(C*(d+s^3/N))+(C'+H)*(C*(N/h^4)):=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a dpos) pos) (mul_le_mul_of_nonneg_right b pos2)
         _ =_:=by ring
  have sub':{x:Rows N p| |score x-s|≤W x}⊆{x| |score x-s|≤W x ∧ W x≤1/s}∪{x|1/s<W x}:=by
    intro x hx;rcases le_or_gt (W x) (1/s) with good|bad;exact Or.inl ⟨hx,good⟩;exact Or.inr bad
  have risk:=plain_width_risk P w₁ w₂ i₁ i₂ wn₁ wn₂ (one_div_pos.mpr sp)
  apply ((measureReal_mono (μ:=sample P N) sub').trans (measureReal_union_le ..)).trans
  exact add_le_add high (risk.trans_eq (by rw [div_div_eq_mul_div,div_one,mul_comm]))

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 8. One-sided maximum with a random width -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

theorem center {M K η c u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K) (ep:0<η) (eu:η<1) (cp:0<c):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d:ℝ},η≤gaussianMaxCDF A s → gaussianMaxCDF A s≤1-η → 0≤d →
    ∀(w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ), Measurable w₁ → Measurable w₂ →
    (∀x,0≤w₁ x) → (∀x,0≤w₂ x) →
    let N:=k+l
    let H:=c*sqrt N/sqrt (logSize N p)
    let τ:=fun m (j:Fin p)=>(sample P m).tilted (fun x=>∑i,(s/sqrt N)*cut H (x i j))
    let W:=fun x:Rows N p=>w₁ (halves k l x).1+w₂ (halves k l x).2
    Integrable w₁ (sample P k) → Integrable w₂ (sample P l) →
    (∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)≤d →
    (3≤s → ∀j, Integrable w₁ (τ k j) ∧ Integrable w₂ (τ l j) ∧
      (∫x,w₁ x ∂τ k j)+(∫x,w₂ x ∂τ l j)≤d) →
    (sample P N).real {x| |score x-s|≤W x} ≤
      C*((1+sqrt (2*log p))*d+(rate N p)^2):=by
  let S:=gaussianSaddleCap η
  have Sn:0≤S:=sqrt_nonneg _
  have c4:0≤1/c^4:=by positivity
  obtain ⟨r,U,rp,Up,high⟩:=high_max up r0 r1 (show 0≤S*c by positivity) Mn (show 0≤S/c^3 by positivity) Kp ep
  obtain ⟨F,Fp,low⟩:=low_max up r0 r1 Mn Kp ep
  let ε:=min 1 (r/(1+S^3))
  have εp:0<ε:=by dsimp only [ε];positivity
  have eps:0≤1/ε^2:=by positivity
  let C:=1/ε^2+F+U*(1+3*S^3+1/c^4)+S+1
  have Cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,Cp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P κ A data gap fac s d central upper dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ N H τ W i₁ i₂ mean tilt
  let q:=1+sqrt (2*log (p:ℝ))
  let m:=sqrt (N:ℝ)
  let t:=rate N p
  let D:=logSize N p
  have d1:1≤D:=logSize_ge_one N p
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have mp:0<m:=sqrt_pos.mpr np
  have te:t=D*sqrt D/m:=rate_sqrt_form
  have tn:0≤t:=(positive_rate N p).le
  have dp:0<D:=by linarith only [d1]
  have ms:m^2=(N:ℝ):=sq_sqrt np.le
  have ts:t^2=D^3/N:=by rw [te,div_pow,mul_pow,sq_sqrt dp.le,ms];ring
  have lo:1/(N:ℝ)≤t^2:=by rw [ts];exact div_le_div_of_nonneg_right (one_le_pow₀ d1) np.le
  have q1:1≤q:=by dsimp only [q];linarith only [sqrt_nonneg (2*log (p:ℝ))]
  have qd:0≤q*d:=mul_nonneg (zero_le_one.trans q1) dn
  have sum:0≤q*d+t^2:=add_nonneg qd (sq_nonneg _)
  by_cases small:t≤ε
  · have ru:t≤1:=small.trans (min_le_left ..)
    by_cases hs:3≤s
    · have sn:0≤s:=by linarith
      have h:=compatibility_at_hi (n:=N) P A data fac ep eu cp sn upper ru
      change 0<H ∧ s^3/m≤S^3*t ∧ (s/m)*H≤S*c ∧ s*m/H^3≤S/c^3 ∧ (N:ℝ)/H^4≤(1/c^4)*t ∧ s≤S*q ∧ q/m≤3*t at h
      obtain ⟨hp,cu,lev,bias,four,scale,risk⟩:=h
      have re:t≤r/(1+S^3):=small.trans (min_le_right ..)
      have tri:s^3/m≤r:=cu.trans (by
        have f:=(le_div_iff₀ (show 0<1+S^3 by positivity)).mp re
        nlinarith only [f,tn])
      let w:=(∫x,w₁ x ∂sample P k)+(∫x,w₂ x ∂sample P l)
      have w0:0≤w:=add_nonneg (integral_nonneg wn₁) (integral_nonneg wn₂)
      have z: (sample P N).real {x| |score x-s|≤W x}≤U*(q*(d+s^3/N)+(N:ℝ)/H^4)+s*w:=
        high bal₁ bal₂ P A data gap fac hs central tri hp lev bias dn w₁ w₂ wm₁ wm₂ wn₁ wn₂ (tilt hs) i₁ i₂
      have h₁:q*(s^3/(N:ℝ))≤3*S^3*t^2:=by
        apply le_trans _ (show (3*t)*(S^3*t)=3*S^3*t^2 by ring).le
        have e:=mul_le_mul risk cu (show 0≤s^3/m by positivity) (by positivity)
        exact le_trans (by rw [←ms];exact (by ring : q*(s^3/m^2)=q/m*(s^3/m)).le) e
      have h₂:(N:ℝ)/H^4≤(1/c^4)*t^2:=by
        have id:(N:ℝ)/H^4=(1/c^4)*(D^2/N):=by
          change (N:ℝ)/(c*m/sqrt D)^4=_
          rw [div_pow,mul_pow,show (sqrt D)^4=D^2 by rw [show 4=2*2 from rfl,pow_mul,sq_sqrt dp.le],
            show m^4=(N:ℝ)^2 by rw [show 4=2*2 from rfl,pow_mul,ms]]
          field_simp;ring
        rw [id,ts]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_right₀ d1 (by decide:2≤3)) np.le) c4
      have cap:q*(d+s^3/N)+(N:ℝ)/H^4≤q*d+(3*S^3+1/c^4)*t^2:=by
        rw [mul_add,add_assoc,add_mul (3*S^3)];exact add_le_add_left (add_le_add h₁ h₂) _
      have cap':s*w≤S*(q*d):=(mul_le_mul scale mean w0 (mul_nonneg Sn (zero_le_one.trans q1))).trans_eq (by ring)
      apply z.trans ((add_le_add (mul_le_mul_of_nonneg_left cap Up.le) cap').trans _)
      have a₀:0≤1/ε^2:=by positivity
      have bsc:U+S≤C:=by dsimp only [C];nlinarith only [a₀,Fp.le,mul_nonneg Up.le c4,mul_nonneg Up.le (pow_nonneg Sn 3)]
      have btr:U*(3*S^3+1/c^4)≤C:=by dsimp only [C];nlinarith only [a₀,Fp.le,Sn,Up.le]
      change _≤C*(q*d+t^2)
      convert add_le_add (mul_le_mul_of_nonneg_right bsc qd) (mul_le_mul_of_nonneg_right btr (sq_nonneg t)) using 1 <;> ring
    · have z:=low bal₁ bal₂ P A data gap fac (le_of_not_ge hs) central w₁ w₂ wm₁ wm₂ wn₁ wn₂ i₁ i₂
      have a:=add_le_add (mean.trans (le_mul_of_one_le_left dn q1)) lo
      have cmajor:F≤C:=by dsimp only [C];linarith only [eps,mul_nonneg Up.le (show 0≤1+3*S^3+1/c^4 by positivity),Sn]
      exact z.trans ((mul_le_mul_of_nonneg_left a Fp.le).trans (mul_le_mul_of_nonneg_right cmajor sum))
  · have unit:(sample P N).real {x| |score x-s|≤W x}≤1:=measureReal_le_one
    have one:1≤(1/ε^2)*t^2:=by rw [one_div,mul_comm,←div_eq_mul_inv];exact (one_le_div (sq_pos_of_pos εp)).mpr (pow_le_pow_left₀ εp.le (le_of_not_ge small) 2)
    have cmajor:1/ε^2≤C:=by dsimp only [C];linarith only [Fp.le,mul_nonneg Up.le (show 0≤1+3*S^3+1/c^4 by positivity),Sn]
    exact unit.trans (one.trans (mul_le_mul cmajor (le_add_of_nonneg_left qd) (sq_nonneg _) Cp.le))

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 9. Sign changes and the moment condition on a group width -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {k l n p:ℕ}

theorem rotate_gap (s:Orient p) {P:ProbabilityMeasure (Vec p)} {m:ℕ} {u ρ:ℝ}
    (h:projectedGap P m u ρ):projectedGap (law s P) m u ρ:=by
  intro J ne sz v w b
  let f:=fun x:Vec p=>Complex.exp (Complex.I*((∑j∈J,(v j*x j+w j*((x j)^2-1))):ℝ))
  have a: (∫x,f x ∂(law s P:Measure (Vec p)))=∫x,f (reflect s x) ∂(P:Measure (Vec p)):=
    integral_map (reflect_meas s).aemeasurable (show Measurable f by unfold f;fun_prop).aestronglyMeasurable
  have t:=h J ne sz (fun j=>v j*pm (s j)) w (by simp only [mul_pow,pm_sq,mul_one];exact b)
  change ‖∫x,f x ∂(law s P:Measure (Vec p))‖≤_
  rw [a]
  simpa only [f,reflect,mul_pow,pm_sq,one_mul,mul_assoc] using t

def fourthClass (Q:ProbabilityMeasure (Vec p)) (m:ℝ):Prop:=∀j:Fin p,
    Integrable (fun x:Vec p=>x j^4) (Q:Measure (Vec p)) ∧ (∫x,x j^4 ∂(Q:Measure (Vec p)))≤m

def expanded (M η:ℝ):=exp (2*gaussianSaddleCap (η/2))*M

/-- The width is in Gaussian probability units. No independence between
the width and the observed maximum is required. -/
theorem one_group {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K)
    (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d:ℝ},curve A s∈Icc η (1-η)→0≤d→
    ∀(f:Rows k p→ℝ), (∀Q:ProbabilityMeasure (Vec p),fourthClass Q (expanded M η)→Charge (sample Q k) f d)→
    (sample P (k+l)).real {x|rootDim p* |score x-s|≤f (halves k l x).1}≤
      C*(d+(rate (k+l) p)^2):=by
  let e:=η/2
  have ep':0<e:=by dsimp [e];positivity
  have eu':e<1:=by dsimp [e];linarith
  obtain ⟨C,cp,h⟩:=center up r0 r1 Mn Kp ep' eu' zero_lt_one
  refine ⟨3*C,by positivity,?_⟩
  intro k l p _ _ _ _ bk bl P κ A data gap fac s d central dn f hf
  let n:=k+l
  let m:=sqrt (n:ℝ)
  let D:=logSize n p
  let H:=1*m/sqrt D
  let S:=gaussianSaddleCap e
  have sn:0≤S:=sqrt_nonneg _
  have a:=Move.central_abs A ep central
  have pn:=root_pos p
  let v:=1/rootDim p
  have vp:0<v:=one_div_pos.mpr pn
  have std:fourthClass P (expanded M η):=by
    intro j;refine ⟨(data.1 j).2.2.1,(data.1 j).2.2.2.trans ?_⟩
    exact le_mul_of_one_le_left Mn (one_le_exp_iff.mpr (show 0≤2*S by positivity))
  have c₁:=(hf P std).mul vp.le
  let g:=fun y:Rows l p=>(0:ℝ)
  have ag:=h bk bl P A data gap fac a.1 a.2 (mul_nonneg vp.le dn) (fun y=>v*f y) g
    c₁.meas measurable_const c₁.nn (fun _=>le_rfl) c₁.int (integrable_const _)
    (by simpa only [g,integral_zero,add_zero] using c₁.est)
  have tilted (j:Fin p):Charge (tiltedRows P k (s/m) H j) (fun y=>v*f y) (v*d):=by
    have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
    have mp:0<m:=sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)
    let G:=fun x:Vec p=>s/m*cut H (x j)
    have gm:Measurable G:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
    have cap(x):|G x|≤S:=by
      have h₁:|s|≤S*sqrt D:=gaussian_central_absolute P A data fac ep' eu' a
      dsimp only [G];rw [abs_mul,abs_div,abs_of_pos mp]
      apply (mul_le_mul (div_le_div_of_nonneg_right h₁ mp.le)
        (abs_cut_cap (by unfold H;positivity) _) (abs_nonneg _) (by positivity)).trans_eq
      dsimp only [H];field_simp
    have eq:tiltedRows P k (s/m) H j=sample (rowTilt P G gm cap) k:=sample_tilt_eq P G gm cap _
    rw [eq];exact (hf _ (fun i=>tilted_fourth P data i G gm cap)).mul vp.le
  have pr:=ag (by
    intro _ j
    letI:=tilted_probability P l (s/m) H j (by unfold H;positivity)
    have t:=tilted j
    refine ⟨t.int,?_,?_⟩
    · change Integrable g (tiltedRows P l (s/m) H j)
      exact integrable_const _
    · simpa only [g,integral_zero,add_zero] using t.est)
  apply le_trans (measureReal_mono ?_) (pr.trans ?_)
  · intro x hx
    change rootDim p* |score x-s|≤_ at hx
    change |score x-s|≤v*f _+0
    rw [add_zero,show v=1/rootDim p from rfl,one_div,inv_mul_eq_div]
    exact (le_div_iff₀ pn).mpr (by rwa [mul_comm])
  · have z:=mul_le_mul_of_nonneg_right (root_comparison p) (mul_nonneg vp.le dn)
    have z':(1+sqrt (2*log p))*(v*d)≤3*d:=z.trans_eq (by dsimp only [v];field_simp;ring)
    apply (mul_le_mul_of_nonneg_left (add_le_add_right z' _) cp.le).trans
    nlinarith only [mul_nonneg cp.le (sq_nonneg (rate (k+l) p))]

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 10. The absolute maximum -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {k l n p:ℕ}

theorem absolute {M K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K)
    (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d:ℝ},curve A s∈Icc η (1-η)→0≤d→
    ∀(f:Rows k p→ℝ), (∀Q:ProbabilityMeasure (Vec p),fourthClass Q (expanded M η)→Charge (sample Q k) f d)→
    (∀x,f (rows (negs p) x)=f x)→
    (sample P (k+l)).real {x|rootDim p* |maximum .absolute x-s|≤f (halves k l x).1}≤
      C*(d+(rate (k+l) p)^2):=by
  obtain ⟨C,cp,h⟩:=one_group up r0 r1 Mn Kp ep eu
  refine ⟨2*C,by positivity,?_⟩
  intro k l p _ _ _ _ bk bl P κ A data gap fac s d central dn f hf inv
  let E:Set (Rows (k+l) p):={x|rootDim p* |score x-s|≤f (halves k l x).1}
  let z:=negs p
  have incl:{x:Rows (k+l) p|rootDim p* |maximum .absolute x-s|≤f (halves k l x).1}⊆E∪rows z ⁻¹' E:=by
    intro x hx
    change rootDim p* |maximum .absolute x-s|≤_ at hx
    rcases either_max x with l₁|l₂
    · rw [l₁] at hx;exact Or.inl hx
    · right;rw [l₂] at hx
      change rootDim p* |score (rows (negs p) x)-s|≤f (rows (negs p) (halves k l x).1)
      rwa [inv]
  have v:=h bk bl P A data gap fac central dn f hf
  have h' : curve (factor z A) s∈Icc η (1-η):=by rwa [curve_eq]
  have w:=h bk bl (law z P) (factor z A) (rotated _ P data) (rotate_gap z gap) (factor_ok _ fac) h' dn f hf
  have pull:(sample P (k+l)).real (rows z ⁻¹' E)≤(sample (law z P) (k+l)).real E:=
    ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law z P (k+l)).measure_preimage_le _)
  apply ((measureReal_mono incl).trans (measureReal_union_le ..)).trans
  exact (add_le_add v (pull.trans w)).trans_eq (by ring)

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 11. A fixed family of overlapping row groups -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {k l n p:ℕ}
abbrev Blocks:=Fin 5 × Fin 5

def part (i:Fin n):Fin 5:=⟨i.val%5,by omega⟩
def block (n:ℕ) (a:Fin 5):Finset (Fin n):=Finset.univ.filter (fun i=>part i=a)

theorem block_card (n:ℕ) (a:Fin 5):(block n a).card ≤ (n+4)/5:=by
  apply le_trans _ (Finset.card_range ((n+4)/5)).le
  apply Finset.card_le_card_of_injOn (fun i=>i.val/5)
  · intro i _;rw [Finset.mem_range];omega
  · intro i hi j hj e
    have h:(i.val%5=j.val%5):=congrArg Fin.val
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    change i.val/5=j.val/5 at e
    apply Fin.ext;omega

def selected (k l:ℕ) (e:Equiv.Perm (Fin (k+l))):Finset (Fin (k+l)):=
  Finset.univ.image (fun i:Fin k=>e (Fin.castAdd l i))

/-- Any pair of rows fits in one of a fixed number of groups, every
one of which leaves at least one third of the sample for smoothing. -/
theorem permutations (k l:ℕ) (big:2*((k+l+4)/5)≤k) :
    ∃f:Blocks→Equiv.Perm (Fin (k+l)),∀a:Blocks,
      block (k+l) a.1 ∪ block (k+l) a.2 ⊆ selected k l (f a):=by
  classical
  suffices ∀a:Blocks,∃e:Equiv.Perm (Fin (k+l)),
      block (k+l) a.1 ∪ block (k+l) a.2 ⊆ selected k l e from Classical.axiomOfChoice this
  intro a
  let I:=block (k+l) a.1 ∪ block (k+l) a.2
  have ic:I.card≤k:=by
    apply (Finset.card_union_le ..).trans
    exact (add_le_add (block_card _ _) (block_card _ _)).trans (by omega)
  obtain ⟨T,it,ct⟩:=Finset.exists_superset_card_eq ic (by rw [Fintype.card_fin];omega)
  let U:=Finset.univ.image (Fin.castAdd l : Fin k→Fin (k+l))
  have cu:U.card=k:=by rw [show U=_ from rfl,Finset.card_image_of_injective _ (Fin.castAdd_injective k l),Finset.card_univ,Fintype.card_fin]
  let r:=Finset.equivOfCardEq (cu.trans ct.symm)
  let e:=r.extendSubtype
  refine ⟨e,it.trans ?_⟩
  intro i hi
  obtain ⟨⟨j,hj⟩,eq⟩:=r.surjective ⟨i,hi⟩
  obtain ⟨b,_,eb⟩:=Finset.mem_image.mp hj
  refine Finset.mem_image.mpr ⟨b,Finset.mem_univ _,?_⟩
  change e (Fin.castAdd l b)=i
  rw [eb];dsimp only [e];rw [Equiv.extendSubtype_apply_of_mem r j hj]
  exact congrArg Subtype.val eq

def shuffle (e:Equiv.Perm (Fin n)) (x:Rows n p):Rows n p:=fun i=>x (e i)
theorem perm_law (P:ProbabilityMeasure (Vec p)) (e:Equiv.Perm (Fin n)):
    MeasurePreserving (shuffle e) (sample P n) (sample P n):=by
  have h:=measurePreserving_piCongrLeft (fun _:Fin n=>(P:Measure (Vec p))) e.symm
  have eq:shuffle (p:=p) e = ⇑(MeasurableEquiv.piCongrLeft (fun _:Fin n=>Vec p) e.symm):=by
    funext x j;obtain ⟨i,rfl⟩:=e.symm.surjective j
    simp [shuffle,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  rw [eq];exact h

theorem perm_max [NeZero p] (e:Equiv.Perm (Fin n)) (x:Rows n p):
    SelfNormalized.Experiments.maximum .absolute (shuffle e x)=SelfNormalized.Experiments.maximum .absolute x:=by
  have eq (j:Fin p):SelfNormalized.Experiments.component (shuffle e x) j=SelfNormalized.Experiments.component x j:=by
    change (∑i,x (e i) j)/sqrt (∑i,x (e i) j^2)=(∑i,x i j)/sqrt (∑i,x i j^2)
    rw [Equiv.sum_comp e (fun i=>x i j),Equiv.sum_comp e (fun i=>x i j^2)]
  apply le_antisymm <;> rw [SelfNormalized.Experiments.maximum_le_iff] <;> intro j
  · rw [eq];exact (SelfNormalized.Experiments.maximum_le_iff .absolute x _).mp le_rfl j
  · rw [←eq];exact (SelfNormalized.Experiments.maximum_le_iff .absolute (shuffle e x) _).mp le_rfl j

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 12. Locating a discarded column in at least one group -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {k l n p:ℕ}

def groupOmit (n p:ℕ) (c:ℝ) (j:Fin p):Set (Rows k p):=
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  {x|omitted (fun i=>x i j) (c*sqrt n/(m*D)) (c*sqrt n/(m*sqrt D))
    (c*sqrt n/sqrt D) ((1/(m*D))/5)}

theorem hit_total (x:Vec n) (t:ℝ):
    (∑i,hit t (x i))=(((Finset.univ.filter (fun i=>t< |x i|)).card:ℕ):ℝ):=by
  simp only [hit,Finset.sum_boole]

theorem witness (e:Blocks→Equiv.Perm (Fin (k+l)))
    (cov:∀a:Blocks,block (k+l) a.1 ∪ block (k+l) a.2 ⊆ selected k l (e a))
    (x:Rows (k+l) p) (c:ℝ) (j:Fin p) (ho:x∈omittedColumn c j):
    ∃a:Blocks,(halves k l (shuffle (e a) x)).1∈groupOmit (k+l) p c j:=by
  classical
  let n:=k+l
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let lo:=c*sqrt n/(m*D)
  let mid:=c*sqrt n/(m*sqrt D)
  let hi:=c*sqrt n/sqrt D
  let h:=1/(m*D)
  let Y:Vec n:=fun i=>x i j
  let take:=fun (a:Blocks) (i:Fin k)=>e a (Fin.castAdd l i)
  let Z:=fun (a:Blocks) (i:Fin k)=>Y (take a i)
  have go(i:Fin n):i∈block n (part i):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have pair(i r:Fin n):∃a:Blocks,∃b d:Fin k,take a b=i ∧ take a d=r:=by
    let a:Blocks:=(part i,part r)
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp (cov a (Finset.mem_union_left _ (go i)))
    obtain ⟨d,_,hd⟩:=Finset.mem_image.mp (cov a (Finset.mem_union_right _ (go r)))
    exact ⟨a,b,d,hb,hd⟩
  change omitted Y lo mid hi h at ho
  change ∃a:Blocks,omitted (Z a) lo mid hi (h/5)
  rcases ho with high|two|middleBig
  · rw [hit_total] at high
    obtain ⟨i,hi'⟩:=Finset.card_pos.mp (by exact_mod_cast high :
      0<(Finset.univ.filter (fun i=>hi< |Y i|)).card)
    obtain ⟨a,b,_,hb,_⟩:=pair i i
    refine ⟨a,Or.inl ?_⟩
    rw [hit_total]
    have hb':hi< |Z a b|:=by dsimp only [Z];rw [hb];exact (Finset.mem_filter.mp hi').2
    have cc:1≤(Finset.univ.filter (fun i=>hi< |Z a i|)).card:=Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb'⟩⟩
    exact_mod_cast cc
  · rw [hit_total] at two
    have big:2≤(Finset.univ.filter (fun i=>mid< |Y i|)).card:=by exact_mod_cast two
    obtain ⟨i,r,oi,orr,ne⟩:=Finset.one_lt_card_iff.mp big
    obtain ⟨a,b,d,hb,hd⟩:=pair i r
    refine ⟨a,Or.inr (Or.inl ?_)⟩
    rw [hit_total]
    have hb':mid< |Z a b|:=by dsimp only [Z];rw [hb];exact (Finset.mem_filter.mp oi).2
    have hd':mid< |Z a d|:=by dsimp only [Z];rw [hd];exact (Finset.mem_filter.mp orr).2
    have bd:b≠d:=fun u=>ne (hb.symm.trans ((congrArg (take a) u).trans hd))
    have cc:2≤(Finset.univ.filter (fun i=>mid< |Z a i|)).card:=Finset.one_lt_card_iff.mpr
      ⟨b,d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb'⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd'⟩,bd⟩
    exact_mod_cast cc
  · let F:=fun i:Fin n=>middle n lo mid (Y i)
    have fn(i):0≤F i:=by unfold F middle;split <;> positivity
    obtain ⟨a,good⟩:∃a:Fin 5,h/5<∑i∈block n a,F i:=by
      apply Classical.byContradiction;intro no;push_neg at no
      have u:=Finset.sum_le_sum (s:=Finset.univ) fun a _=>no a
      unfold block at u
      rw [Finset.sum_fiberwise,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at u
      norm_num at u
      change h<∑i,F i at middleBig
      linarith only [u,middleBig]
    let t:Blocks:=(a,a)
    refine ⟨t,Or.inr (Or.inr ?_)⟩
    have sub:block n a⊆selected k l (e t):=fun i hi=>cov t (Finset.mem_union_left _ hi)
    have bound:=Finset.sum_le_sum_of_subset_of_nonneg sub (f:=F) (fun i _ _=>fn i)
    have inj:Function.Injective (take t):=(e t).injective.comp (Fin.castAdd_injective k l)
    change (∑i∈block n a,F i)≤∑i∈Finset.univ.image (take t), F i at bound
    rw [Finset.sum_image inj.injOn] at bound
    have hle:=good.trans_le bound
    refine hle.trans_le (Finset.sum_le_sum ?_)
    intro i _
    change middle n lo mid (Z t i)≤middle k lo mid (Z t i)
    have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
    have kl:(k:ℝ)≤n:=by exact_mod_cast (Nat.le_add_right k l)
    unfold middle;split
    · exact div_le_div_of_nonneg_left (sq_nonneg _) kp kl
    · exact le_rfl

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 13. Uniform fourth-moment estimate on each group -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

theorem group_meas {n k p:ℕ} (c:ℝ) (j:Fin p):MeasurableSet (groupOmit (k:=k) n p c j):=by
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let t₀:=c*sqrt n/(m*D)
  let t₁:=c*sqrt n/(m*sqrt D)
  let t₂:=c*sqrt n/sqrt D
  have X(i:Fin k):Measurable (fun x:Rows k p=>x i j):=by fun_prop
  have absX(i:Fin k):Measurable (fun x:Rows k p=>|x i j|):=continuous_abs.measurable.comp (X i)
  have hm(t:ℝ)(i:Fin k):Measurable (fun x:Rows k p=>hit t (x i j)):=by
    exact Measurable.ite (measurableSet_lt measurable_const (absX i)) measurable_const measurable_const
  have mm(i:Fin k):Measurable (fun x:Rows k p=>middle k t₀ t₁ (x i j)):=by
    exact Measurable.ite ((measurableSet_lt measurable_const (absX i)).inter (measurableSet_le (absX i) measurable_const)) (((X i).pow_const 2).div_const _) measurable_const
  exact (measurableSet_le measurable_const (Finset.measurable_sum _ fun i _=>hm t₂ i)).union
    ((measurableSet_le measurable_const (Finset.measurable_sum _ fun i _=>hm t₁ i)).union
      (measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _=>mm i)))

theorem group_price {n k p : ℕ} [NeZero k] [NeZero n] [NeZero p]
    (P : ProbabilityMeasure (Vec p)) (j : Fin p) {M c : ℝ}
    (cp : 0<c) (cu : c≤1/8) (small:k≤n) (large:n≤3*k) (ru : rate n p ≤ 1)
    (fi : Integrable (fun x : Vec p => (x j)^4) (P : Measure (Vec p)))
    (fourth : (∫ x, (x j)^4 ∂(P : Measure (Vec p))) ≤ M) :
    (sample P k).real (groupOmit n p c j) ≤ 25*deletionConstant M c*(rate n p)^2 := by
  let D := logSize n p
  let r := rate n p
  let m : ℝ := truncOrder r
  have D1 : 1≤D := logSize_ge_one n p
  have Dp : 0<D := by linarith
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have rp : 0<r := div_pos (Real.rpow_pos_of_pos Dp _) (sqrt_pos.mpr np)
  have Kcap := truncation_budget rp ru
  have m1 : 1≤m := by
    have y1 : 1≤log (exp 1/r) := by
      rw [Real.log_div (exp_pos _).ne' rp.ne',Real.log_exp]
      linarith [Real.log_nonpos rp.le ru]
    have h : (1:ℕ) ≤ truncOrder r := Nat.one_le_ceil_iff.mpr (by linarith)
    change (1:ℝ) ≤ (truncOrder r:ℝ)
    exact_mod_cast h
  have mp : 0<m := by linarith
  have Mn : 0≤M := (integral_nonneg (μ:=(P : Measure (Vec p)))
    (f:=fun x : Vec p => (x j)^4) (fun _ => by positivity)).trans fourth
  have kp:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have kn:(k:ℝ)≤n:=by exact_mod_cast small
  have nk:(n:ℝ)≤3*(k:ℝ):=by exact_mod_cast large
  have cap : (c*√(n:ℝ)/(m*√D))^2/(k:ℝ) ≤ ((1/(m*D))/5)/2 := by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt Dp.le,sq_sqrt np.le]
    have z:30*c^2≤m:=by nlinarith only [m1,pow_le_pow_left₀ cp.le cu 2]
    have bound:10*c^2*n≤m*k:=by
      calc _ ≤10*c^2*(3*k):=mul_le_mul_of_nonneg_left nk (by positivity)
           _ =30*c^2*k:=by ring
           _ ≤_:=mul_le_mul_of_nonneg_right z kp.le
    field_simp
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [bound,mul_le_mul_of_nonneg_left bound (show 0≤m*D by positivity)]
  let T := c*√(n:ℝ)/(m*√D)
  let V := c*√(n:ℝ)/√D
  let U := c*√(n:ℝ)/(m*D)
  let h := 1/(m*D)
  have d := column_deletion_probability P k (NeZero.pos _) (fun x => x j) (measurable_pi_apply j)
    M (h/5) U T V (by dsimp [h];positivity) (by dsimp [U];positivity)
    (by dsimp only [T]; positivity) (by dsimp [V];positivity) cap fi fourth
  apply d.trans
  have km:((k-1:ℕ):ℝ)≤n:=by exact_mod_cast (Nat.sub_le k 1).trans small
  have small₂:((k:ℝ)*((k-1:ℕ):ℝ)/2)*(M/T^4)^2≤((n:ℝ)^2/2)*(M/T^4)^2:=by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sq];exact div_le_div_of_nonneg_right (mul_le_mul kn km (by positivity) np.le) (by norm_num)
  have rr:r^2=D^3/(n:ℝ):=rate_squared
  rw [rr] at Kcap
  have algebra:=scaled_deletion_price D1 np m1 cp Mn Kcap
  let A:=(n:ℝ)*(M/V^4)
  let B:=((n:ℝ)^2/2)*(M/T^4)^2
  have ab:0≤A+B:=by dsimp [A,B];positivity
  have b₀:=add_le_add (mul_le_mul_of_nonneg_right kn (show 0≤M/V^4 by positivity)) small₂
  have b₁:A+B≤25*(A+B):=by linarith only [ab]
  have b₂:2*(M/U^2)^2/(h/5)^2=25*(2*(M/U^2)^2/h^2):=by ring
  apply (add_le_add (b₀.trans b₁) b₂.le).trans
  rw [←mul_add,mul_assoc (25:ℝ),rr]
  exact mul_le_mul_of_nonneg_left algebra (by norm_num)

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 14. Fraction of discarded columns and its tilted mean -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

variable {n k l p:ℕ}

def groupMass (n:ℕ) (c:ℝ) (x:Rows k p):ℝ:=
  (∑j:Fin p,(groupOmit n p c j).indicator (fun _=>(1:ℝ)) x)/p
def lost (c:ℝ) (x:Rows n p):Finset (Fin p):=by
  classical
  exact Finset.univ.filter (fun j=>x∈omittedColumn c j)
@[simp] theorem mem_lost (c:ℝ) (x:Rows n p) (j:Fin p):j∈lost c x↔x∈omittedColumn c j:=by
  classical
  simp [lost]

theorem group_charge [NeZero n] [NeZero p] [NeZero k] {c M:ℝ} (cp:0<c) (cu:c≤1/8)
    (small:k≤n) (large:n≤3*k) (ru:rate n p≤1)
    (Q:ProbabilityMeasure (Vec p)) (m:fourthClass Q M):
    Charge (sample Q k) (groupMass n c) (25*deletionConstant M c*(rate n p)^2):=by
  let μ:=sample Q k
  let F:=fun j:Fin p=>(groupOmit (k:=k) n p c j).indicator (fun _=>(1:ℝ))
  have fm(j):Measurable (F j):=measurable_const.indicator (group_meas _ _)
  have fi(j):Integrable (F j) μ:=(integrable_const _).indicator (group_meas _ _)
  have fn(j)(x):0≤F j x:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  let v:=25*deletionConstant M c*(rate n p)^2
  have b(j): (∫x,F j x ∂μ)≤v:=by
    dsimp only [F]
    rw [integral_indicator (group_meas _ _),setIntegral_const,smul_eq_mul,mul_one]
    exact group_price Q j cp cu small large ru (m j).1 (m j).2
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  refine ⟨(Finset.measurable_sum _ fun i _=>fm i).div_const _,
    fun x=>div_nonneg (Finset.sum_nonneg fun i _=>fn i x) pp.le,
    (integrable_finset_sum _ fun i _=>fi i).div_const _,?_⟩
  change (∫x,(∑j,F j x)/(p:ℝ) ∂μ)≤v
  rw [integral_div,integral_finset_sum _ (fun j _=>fi j)]
  apply (div_le_iff₀ pp).mpr
  have r:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>b j
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm v] using r

theorem group_inv (x:Rows k p) (n:ℕ) (c:ℝ):groupMass n c (rows (negs p) x)=groupMass n c x:=by
  unfold groupMass;congr 1
  apply Finset.sum_congr rfl;intro j _
  have eq:rows (negs p) x∈groupOmit n p c j↔x∈groupOmit n p c j:=omitted_iff _ _ _ _ _ _ _
  by_cases b:x∈groupOmit n p c j
  · rw [Set.indicator_of_mem (eq.mpr b),Set.indicator_of_mem b]
  · rw [Set.indicator_of_not_mem (mt eq.mp b),Set.indicator_of_not_mem b]

def batch (f:Blocks→Equiv.Perm (Fin (k+l))) (a:Blocks) (x:Rows (k+l) p):Rows k p:=
  (halves k l (shuffle (f a) x)).1

theorem mass_split (e:Blocks→Equiv.Perm (Fin (k+l)))
    (cov:∀a:Blocks,block (k+l) a.1 ∪ block (k+l) a.2 ⊆ selected k l (e a))
    (x:Rows (k+l) p) (c:ℝ):
    ((lost c x).card:ℝ)/p ≤∑a:Blocks,groupMass (k+l) c (batch e a x):=by
  classical
  let F:=fun (a:Blocks) (j:Fin p)=>(groupOmit (k+l) p c j).indicator (fun _=>(1:ℝ)) (batch e a x)
  have fn(a j):0≤F a j:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  have lo(j:Fin p):(if j∈lost c x then (1:ℝ) else 0)≤∑a,F a j:=by
    split
    next m =>
      obtain ⟨a,h⟩:=witness e cov x c j ((mem_lost ..).mp m)
      apply le_trans _ (Finset.single_le_sum (f:=fun i=>F i j) (fun i _=>fn i j) (Finset.mem_univ a))
      exact (Set.indicator_of_mem h (f:=fun _=>(1:ℝ))).symm.le
    next => exact Finset.sum_nonneg fun i _=>fn i j
  have z:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>lo j
  rw [Finset.sum_boole,Finset.sum_comm] at z
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at z
  change _≤∑a,(∑j,F a j)/p
  rw [←Finset.sum_div]
  exact div_le_div_of_nonneg_right z (Nat.cast_nonneg _)

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 15. The second-order strip for the full fraction -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {k l p n:ℕ}

def fraction (c:ℝ) (x:Rows n p):ℝ:=((lost c x).card:ℝ)/p

theorem find_group (e:Blocks→Equiv.Perm (Fin (k+l)))
    (cov:∀a:Blocks,block (k+l) a.1 ∪ block (k+l) a.2 ⊆ selected k l (e a))
    (x:Rows (k+l) p) (c:ℝ):
    ∃a:Blocks,fraction c x≤25*groupMass (k+l) c (batch e a x):=by
  let f:=fun a:Blocks=>groupMass (k+l) c (batch e a x)
  obtain ⟨i,_,big⟩:=Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i,(mass_split e cov x c).trans ?_⟩
  have h:=Finset.sum_le_sum big
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  exact h

/-- A single strip covers the random fraction of columns discarded from
the analysis. The balancing groups and permutations are used only in
the proof. -/
theorem lost_strip {M K η u γ c J:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1) (Mn:0≤M) (Kp:0<K)
    (ep:0<η) (eu:η<1/2) (cp:0<c) (cu:c≤1/8) (jn:0≤J):
    ∃C:ℝ,0<C ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p],∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → projectedGap P 1 u γ →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s,curve A s∈Icc η (1-η)→
    (sample P n).real {x|rootDim p* |maximum .absolute x-s|≤J*(fraction c x+(rate n p)^2)}≤
      C*(rate n p)^2:=by
  obtain ⟨C,cp',strip⟩:=absolute up r0 r1 Mn Kp ep eu
  let U:=25*deletionConstant (expanded M η) c
  have un:0≤U:=by unfold U deletionConstant expanded;positivity
  let V:=25*J*U+J
  have vn:0≤V:=by unfold V;positivity
  let T:=25*C*(V+1)+10
  have t10:10≤T:=le_add_of_nonneg_left (by positivity)
  have tp:0<T:=by linarith
  refine ⟨T,tp,?_⟩
  intro n p _ _ P κ A data gap fac s cent
  by_cases large:1≤T*(rate n p)^2
  · exact measureReal_le_one.trans large
  have small:=not_le.mp large
  have ru:rate n p≤1:=by
    by_contra! h
    have u₁:=one_le_pow₀ (n:=2) h.le
    exact large (one_le_mul_of_one_le_of_one_le (by linarith) u₁)
  have hn:10<n:=by
    rw [rate_squared,←mul_div_assoc] at small
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    have le:=le_mul_of_one_le_right tp.le (one_le_pow₀ (n:=3) (logSize_ge_one n p))
    have a:10<(n:ℝ):=by linarith only [le,t10,(div_lt_iff₀ np).mp small]
    exact_mod_cast a
  suffices aux:∀(k l:ℕ) [NeZero k] [NeZero l] [NeZero (k+l)],
      k+l≤3*k → k+l≤3*l → 2*((k+l+4)/5)≤k → rate (k+l) p≤1→
      (sample P (k+l)).real {x|rootDim p* |maximum .absolute x-s|≤J*(fraction c x+(rate (k+l) p)^2)}≤
        T*(rate (k+l) p)^2 by
    let k:=2*((n+4)/5)
    let l:=n-k
    have e:k+l=n:=by unfold l k;omega
    haveI:NeZero k:=⟨by unfold k;omega⟩
    haveI:NeZero l:=⟨by unfold l k;omega⟩
    haveI:NeZero (k+l):=⟨by omega⟩
    have z:=aux k l (by unfold k l;dsimp [k];omega) (by unfold k l;dsimp [k];omega)
      (by rw [e]) (by rwa [e])
    let claim (m:ℕ) [NeZero m]:Prop:=(sample P m).real {x|rootDim p* |maximum .absolute x-s|≤J*(fraction c x+(rate m p)^2)}≤T*(rate m p)^2
    change claim n
    change claim (k+l) at z
    simpa only [e] using z
  intro k l _ _ _ bk bl big rk
  let r:=(rate (k+l) p)^2
  have rn:0≤r:=sq_nonneg _
  let f:=fun y:Rows k p=>(25*J)*groupMass (k+l) c y+J*r
  have hf(Q:ProbabilityMeasure (Vec p))(q:fourthClass Q (expanded M η)):Charge (sample Q k) f (V*r):=by
    have z:=group_charge cp cu (Nat.le_add_right k l) bk rk Q q
    have y:=(z.mul (show 0≤25*J by positivity)).shift (mul_nonneg jn rn)
    rw [show V*r=25*J*(U*r)+J*r by dsimp only [V];ring]
    exact y
  have inv(x):f (rows (negs p) x)=f x:=by dsimp only [f];rw [group_inv]
  have cost:=strip bk bl P A data gap fac cent (mul_nonneg vn rn) f hf inv
  obtain ⟨e,cov⟩:=permutations k l big
  let E:Set (Rows (k+l) p):={x|rootDim p* |maximum .absolute x-s|≤f (halves k l x).1}
  let N:=fun a:Blocks=>shuffle (e a) ⁻¹' E
  have sub:{x:Rows (k+l) p|rootDim p* |maximum .absolute x-s|≤J*(fraction c x+r)} ⊆⋃a,N a:=by
    intro x hx
    obtain ⟨a,hi⟩:=find_group e cov x c
    apply Set.mem_iUnion.mpr;refine ⟨a,?_⟩
    change rootDim p* |maximum .absolute (shuffle (e a) x)-s|≤f (batch e a x)
    rw [perm_max];dsimp only [f]
    exact hx.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hi r) jn).trans_eq (by ring))
  have each(a): (sample P (k+l)).real (N a)≤C*(V*r+r):=by
    have u:(sample P (k+l)).real (N a)≤(sample P (k+l)).real E:=
      ENNReal.toReal_mono (measure_ne_top _ _) ((perm_law P (e a)).measure_preimage_le _)
    exact u.trans cost
  have all:=((measureReal_mono (μ:=sample P (k+l)) sub).trans (measureReal_iUnion_fintype_le N)).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _=>each i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at all
  apply all.trans;norm_num
  change _≤T*r;dsimp only [T];linarith only [rn]

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 16. Uniform conditional comparison for the omitted columns -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
open SelfNormalized.WildCube.Leverage (adaptive cubic cubic_eq uniform_adaptive colPrice)
variable {n p:ℕ}

theorem restore_all {ν:ProbabilityMeasure ℝ} {x:Rows n p} {c t A d:ℝ}
    (good:adaptive ν t A d x):
    |actual ν x t-retained ν c x t|≤A*(((lost c x).card:ℝ)/p+d):=by
  let μ:=sample ν n
  let F:Set (Vec n):={w|∀j:Fin p,|column (resample x w) j|≤t}
  let R:Set (Vec n):={w|∀j:Fin p,x∉omittedColumn c j→ |column (resample x w) j|≤t}
  let H:=fun j:Fin p=>{w:Vec n|t≤|column (resample x w) j|}
  have sub:F⊆R:=fun _ a j _=>a j
  have cover:R⊆F∪⋃j∈lost c x,H j:=by
    intro w hw
    by_cases z:w∈F
    · exact Or.inl z
    right
    change ¬∀j:Fin p,|column (resample x w) j|≤t at z
    obtain ⟨j,hj⟩:=not_forall.mp z
    have o:j∈lost c x:=(mem_lost ..).mpr (by by_contra u;exact hj (hw j u))
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨o,(not_le.mp hj).le⟩⟩
  have tail:μ.real (⋃j∈lost c x,H j)≤A*(((lost c x).card:ℝ)/p+d):=
    (measureReal_biUnion_finset_le (lost c x) H).trans (good (lost c x))
  change |μ.real F-μ.real R|≤_
  have low:=measureReal_mono (μ:=μ) sub
  have up:=(measureReal_mono (μ:=μ) cover).trans ((measureReal_union_le ..).trans (add_le_add_left tail _))
  rw [abs_of_nonpos (sub_nonpos.mpr low)];linarith only [up]

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 17. Tilted spectral and centering failures at the squared rate -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

theorem exp_cost {n p:ℕ} [NeZero n] [NeZero p]:
    exp (-7*logSize n p)≤(rate n p)^2:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have le:-7*logSize n p≤ -log n:=by
    dsimp only [logSize];linarith [Real.log_natCast_nonneg n,Real.log_natCast_nonneg p]
  have e:=Real.exp_le_exp.mpr le
  rw [Real.exp_neg,Real.exp_log np,←one_div] at e
  rw [rate_squared]
  exact e.trans (div_le_div_of_nonneg_right (one_le_pow₀ (logSize_ge_one _ _)) np.le)

theorem spectral_cost {M κ K L u:ℝ} (kp:0<κ) (up:0<u) :
    ∃ A C:ℝ, 0<A ∧ 0<C ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)), dataClass P M κ K →
    ∀(g:Vec p→ℝ) (_gm:Measurable g) (_cap:∀x,|g x|≤L),
    let D:=logSize n p
    let r:=rate n p
    let hi:=u*sqrt (n:ℝ)/sqrt D
    let κ₀:=exp (-(2*L))*κ
    ((sample P n).tilted (fun x=>∑i,g (x i))).real
      (⋃ k ∈ Finset.Icc 1 (truncOrder r), spectralFailure κ₀ A hi k) ≤ C*r^2 := by
  let k0:=exp (-(2*L))*κ
  have k0p:0<k0:=mul_pos (exp_pos _) kp
  let A:=1+max k0 (4*M/κ)
  have ap:0<A:=by dsimp only [A]; linarith [le_max_left k0 (4*M/κ)]
  have ka:k0≤A:=by dsimp only [A]; linarith [le_max_left k0 (4*M/κ)]
  have bias:4*M≤A*κ := (div_le_iff₀ kp).mp (by dsimp only [A]; linarith [le_max_right k0 (4*M/κ)])
  let V:=(40:ℝ)^8*exp 1
  let z:=(k0^2/(256*A^2))/(11*V)
  let z':=u^2/(A*V)
  let ρ:=min 1 (min z z')
  have vp:0<V:=by dsimp only [V]; positivity
  have zp:0<z:=by dsimp only [z]; positivity
  have zp':0<z':=by dsimp only [z']; positivity
  have ρp:0<ρ:=lt_min zero_lt_one (lt_min zp zp')
  let C:=max 10 (ρ^2)⁻¹
  have c10:(10:ℝ)≤C:=le_max_left ..
  refine ⟨A,C,ap,lt_of_lt_of_le (by norm_num : (0:ℝ)<10) c10,?_⟩
  intro n p _ _ P data g gm cap D r hi κ₀
  have np:0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have d1:1≤D:=logSize_ge_one n p
  have dp:0<D:=lt_of_lt_of_le zero_lt_one d1
  have rp:0<r:=by dsimp only [r];rw [rate_sqrt_form];exact div_pos (mul_pos dp (sqrt_pos.mpr dp)) (sqrt_pos.mpr np)
  by_cases h:r≤ρ
  · have ru:r≤1:=h.trans (min_le_left ..)
    have hz:r≤z:=(h.trans (min_le_right ..)).trans (min_le_left ..)
    have hz':r≤z':=(h.trans (min_le_right ..)).trans (min_le_right ..)
    have small:11*V*r≤k0^2/(256*A^2) := by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0<11*V)).mp hz
    have budget:A*V*r≤u^2 := by rw [mul_comm]; exact (le_div_iff₀ (mul_pos ap vp)).mp hz'
    have m1:1≤(truncOrder r:ℝ) := by
      have w : 1≤log (exp 1/r) := by rw [log_div (exp_pos _).ne' rp.ne',log_exp]; linarith [log_nonpos rp.le ru]
      change 1≤(⌈4*log (exp 1/r)⌉₊:ℝ); linarith [Nat.le_ceil (4*log (exp 1/r))]
    have ds:sqrt D≤D := by
      have sq1:1≤sqrt D:=by simpa using sqrt_le_sqrt d1
      nlinarith only [Real.sq_sqrt dp.le,mul_nonneg (sqrt_nonneg D) (sub_nonneg.mpr sq1)]
    have denom:sqrt D≤(truncOrder r:ℝ)*D:=ds.trans (le_mul_of_one_le_left dp.le m1)
    have cutoff : u*sqrt (n:ℝ)/((truncOrder r:ℝ)*D)≤hi :=
      div_le_div_of_nonneg_left (mul_nonneg up.le (sqrt_nonneg _)) (sqrt_pos.mpr dp) denom
    have bnd:=tilted_active_rows_through_truncation P data kp ap up g gm cap bias rp ru ka small budget cutoff
    exact bnd.trans ((mul_le_mul_of_nonneg_left exp_cost (by norm_num : 0≤(10:ℝ))).trans (mul_le_mul_of_nonneg_right c10 (sq_nonneg _)))
  · let Q:=rowTilt P g gm cap
    rw [sample_tilt_eq P g gm cap]
    have lower:ρ^2≤r^2:=pow_le_pow_left₀ ρp.le (le_of_not_ge h) _
    apply measureReal_le_one.trans
    calc
      (1:ℝ)=(ρ^2)⁻¹*ρ^2 := (inv_mul_cancel₀ (sq_pos_of_pos ρp).ne').symm
      _ ≤ C*r^2 := mul_le_mul (le_max_right ..) lower (sq_nonneg _) (by linarith only [c10])

theorem damping_cost {M κ K B L c V U:ℝ} (kp:0<κ) (cp:0<c) (cu:c≤1)
    (bn:0≤B) (vn:0≤V) (un:0≤U):
    ∃A C:ℝ,0<A ∧ 0<C ∧ ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (a:ℝ) (ℓ:Fin p),
      dataClass P M κ K →
      let D:=logSize n p
      let r:=rate n p
      let m:ℝ:=truncOrder r
      let q:=sqrt D/sqrt n
      let top:=c*sqrt n/sqrt D
      let mid:=top/m
      let lo:=c*sqrt n/(m*D)
      let h:=1/(m*D)
      let k₀:=exp (-(2*L))*κ
      let dc:=exp (2*L)*|a|+M/mid^3+(exp (2*L)+3)*q+top/(n:ℝ)
      let μ:=(sample P n).tilted (fun x=>∑i,a*cut top (x i ℓ))
      |a| *top≤L → |a|≤V*q → r≤1 → globalBandScale A B M L c V U k₀*r≤1 →
      μ.real (centeredBandFailure A B k₀ mid top lo h dc U D (truncOrder r))≤C*r^2+2*(p:ℝ)*exp (-3*D):=by
  obtain ⟨A,C,ap,cc,sp⟩:=spectral_cost (M:=M) (K:=K) (L:=L) kp cp
  refine ⟨A,C,ap,cc,?_⟩
  intro n p _ _ P a ℓ data D r m q top mid lo h k₀ dc μ cap tilt ru window
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have d1:1≤D:=logSize_ge_one n p
  have dp:0<D:=lt_of_lt_of_le zero_lt_one d1
  have ds:0<sqrt D:=sqrt_pos.mpr dp
  have t1:1≤sqrt D:=by simpa only [sqrt_one] using sqrt_le_sqrt d1
  have tp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have rp:0<r:=by change 0<D^((3:ℝ)/2)/sqrt n;positivity
  have mm:1≤m:=by
    have e:1≤log (exp 1/r):=by rw [Real.log_div (exp_pos _).ne' rp.ne',Real.log_exp];linarith only [Real.log_nonpos rp.le ru]
    change 1≤(⌈4*log (exp 1/r)⌉₊:ℝ);linarith only [Nat.le_ceil (4*log (exp 1/r)),e]
  have mp:0<m:=lt_of_lt_of_le zero_lt_one mm
  have hp:0<top:=div_pos (mul_pos cp tp) ds
  have mip:0<mid:=div_pos hp mp
  have mt:mid≤top:=div_le_self hp.le mm
  have k0:0<k₀:=mul_pos (exp_pos _) kp
  have qi:q*mid≤1:=by
    have id:q*mid=c/m:=by change (sqrt D/sqrt n)*(c*sqrt n/sqrt D/m)=c/m;field_simp;ring
    rw [id];exact (div_le_self cp.le mm).trans cu
  have M0:0≤M:=(integral_nonneg (μ:=(P:Measure (Vec p))) (fun x=>show 0≤(x ℓ)^4 by positivity)).trans (data.1 ℓ).2.2.2
  let X:=centerBandConstant M L c V
  let W:=uniformOrderConstant
  let F:=retFreqScale A B
  let H:=A*((40:ℝ)^8*exp 1)/c^2
  have xn:0≤X^2*W:=by dsimp only [W,uniformOrderConstant];positivity
  have fh:0≤4*U*F^2*W:=by dsimp only [W,uniformOrderConstant];positivity
  have hh:0≤H:=by dsimp only [H];positivity
  have frac:0≤8/k₀:=by positivity
  change (1+H+X^2*W*(1+8/k₀)+4*U*F^2*W)*r≤1 at window
  have e1:H*r≤1:=by nlinarith only [window,rp.le,mul_nonneg xn frac,mul_nonneg xn rp.le,mul_nonneg (mul_nonneg xn frac) rp.le,mul_nonneg fh rp.le]
  have e2:X^2*W*r≤1:=by nlinarith only [window,rp.le,mul_nonneg hh rp.le,mul_nonneg (mul_nonneg xn frac) rp.le,mul_nonneg fh rp.le]
  have e3:X^2*W*r≤k₀/8:=by
    have z:X^2*W*(8/k₀)*r≤1:=by nlinarith only [window,rp.le,mul_nonneg hh rp.le,mul_nonneg xn rp.le,mul_nonneg fh rp.le]
    have zz:=mul_le_mul_of_nonneg_right z k0.le
    field_simp at zz;linarith only [zz]
  have e4:4*U*F^2*W*r≤1:=by nlinarith only [window,rp.le,mul_nonneg hh rp.le,mul_nonneg xn rp.le,mul_nonneg (mul_nonneg xn frac) rp.le]
  have rs:A*((40:ℝ)^8*exp 1)*r≤c^2:=by
    apply (div_le_one (sq_pos_of_pos cp)).1
    calc _=H*r:=by dsimp only [H];ring
         _≤1:=e1
  have core:A*m^2≤lo^2:=raw_rows_fit_core_cutoff ap cp rp ru rs
  have lm:lo≤mid:=by
    change c*sqrt n/(m*D)≤(c*sqrt n/sqrt D)/m
    rw [div_div];apply div_le_div_of_nonneg_left (mul_nonneg cp.le tp.le) (mul_pos ds mp)
    have dd:sqrt D≤D:=(le_mul_of_one_le_left ds.le t1).trans_eq (by rw [←sq,sq_sqrt dp.le])
    exact (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left dd mp.le)
  let g:=fun y:Vec p=>a*cut top (y ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have gc(y):|g y|≤L:=by dsimp only [g];rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp.le _) (abs_nonneg _)).trans cap
  have law:μ=sample (rowTilt P g gm gc) n:=sample_tilt_eq P g gm gc n
  letI : IsProbabilityMeasure μ:=by rw [law];infer_instance
  let S:=⋃k∈Finset.Icc 1 (truncOrder r),spectralFailure (n:=n) (p:=p) k₀ A top k
  let E:Set (Rows n p):={x|∃j:Fin p,(dc-top/n≤|blockAverage univ (fun y:Vec p=>cut mid (y j)) x|) ∨
          (¬omitted (fun i=>x i j) lo mid top h ∧ dc≤|(∑i,x i j)/(n:ℝ)|)}
  have bs:μ.real S≤C*r^2:=sp n p P data g gm gc
  have be:μ.real E≤2*(p:ℝ)*exp (-3*D):=by
    have b:=simultaneous_retained_centers (n:=n) P (lo:=lo) (h:=h) data hp.le cap mip hp.le ℓ qi
    change μ.real E≤_
    apply le_trans _ b;apply measureReal_mono (μ:=μ)
    rintro x ⟨j,hj⟩;refine ⟨j,?_⟩;rcases hj with a|a
    · left;dsimp only [dc] at a;linarith only [a]
    · right;exact a
  have sub:centeredBandFailure A B k₀ mid top lo h dc U D (truncOrder r)⊆S∪E:=by
    rintro x ⟨k,km,J,ret,θ,ye,bad⟩;apply Classical.byContradiction;intro non
    have gr:x∉S:=fun a=>non (Or.inl a)
    have cn:x∉E:=fun a=>non (Or.inr a)
    have spec:x∉spectralFailure k₀ A top k:=fun a=>gr (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨km,a⟩⟩)
    have bd(j):|retMeanVec J x j|≤dc:=le_of_not_ge fun z=>cn ⟨J j,Or.inr ⟨ret j,z⟩⟩
    have k1:= (Finset.mem_Icc.mp km).1
    have k2:= (Finset.mem_Icc.mp km).2
    have kn1:(1:ℝ)≤k:=by exact_mod_cast k1
    have k3:(k:ℝ)≤m:=by change (k:ℝ)≤(truncOrder r:ℝ);exact_mod_cast k2
    have l0:0≤lo:=by dsimp only [lo];positivity
    have block:= (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) k3 2) ap.le).trans (core.trans (pow_le_pow_left₀ l0 lm 2))
    have id: c*sqrt n/(m*sqrt D)=mid:=by change _=(c*sqrt n/sqrt D)/m;ring
    have tw:=centered_band_window (n:=n) (L:=L) M0 cp vn ap.le bn un k1 k2 ru (show |a|≤V*sqrt D/sqrt n by convert tilt using 1;dsimp only [q];ring)
    dsimp only at tw
    change 0≤_ ∧ _≤_ ∧ (k:ℝ)*(exp (2*L)*|a|+M/(c*sqrt n/(m*sqrt D))^3+(exp (2*L)+3)*q+top/n)^2≤X^2*W*r ∧ _ at tw
    rw [id] at tw
    have a2:(k:ℝ)*dc^2≤X^2*W*r:=tw.2.2.1
    have dsmall:dc^2≤1:=((le_mul_of_one_le_left (sq_nonneg _) kn1).trans a2).trans e2
    have fn:0<retFreq n k A B:=by dsimp only [retFreq,retFreqScale];positivity
    have rad:U*k*D≤(retFreq n k A B)^2:=(div_le_one (sq_pos_of_pos fn)).mp (tw.2.2.2.trans e4)
    exact bad (actual_centered_band J x k0 ap.le bn mip.le mt block spec bd dsmall (a2.trans e3)
      (fun j i=>retained_observation_bound _ (ret j) i) θ (ye.trans rad))
  exact ((measureReal_mono sub).trans (measureReal_union_le S E)).trans (add_le_add bs be)

theorem band_exception {M κ K B c U:ℝ}
    (kp:0<κ) (cp:0<c) (cu:c≤1) (bn:0≤B) (un:0≤U):
    ∃C C₁ δ:ℝ,0<C ∧ 0<C₁ ∧ 0<δ ∧ δ≤1 ∧ ∀(n p:ℕ) [NeZero n] [NeZero p]
      (P:ProbabilityMeasure (Vec p)),dataClass P M κ K → rate n p≤δ →
      (sample P n).real (originalLinearBandBad M κ B c C U)≤C₁*(rate n p)^2:=by
  obtain ⟨C,S,Cp,Sp,raw⟩:=damping_cost (M:=M) (K:=K) (L:=0) (V:=0) kp cp cu bn le_rfl un
  let G:=globalBandScale C B M 0 c 0 U κ
  let δ:=1/(1+|G|)
  have den:0<1+|G|:=by positivity
  have dp:0<δ:=one_div_pos.mpr den
  have du:δ≤1:=(div_le_one den).mpr (by linarith only [abs_nonneg G])
  refine ⟨C,S+4,δ,Cp,by linarith only [Sp],dp,du,?_⟩
  intro n p _ _ P data dr
  let D:=logSize n p;let r:=rate n p;let m:ℝ:=truncOrder r
  let q:=sqrt D/sqrt n;let top:=c*sqrt n/sqrt D
  let mid:=c*sqrt n/(m*sqrt D);let lo:=c*sqrt n/(m*D);let h:=1/(m*D)
  let dc:=M/mid^3+4*q+top/(n:ℝ)
  let ℓ:Fin p:=0
  let μ:=sample P n
  haveI:IsProbabilityMeasure μ:=inferInstanceAs (IsProbabilityMeasure (sample P n))
  let E:=centeredBandFailure (n:=n) (p:=p) C B κ mid top lo h dc U D (truncOrder r)
  let F:Set (Rows n p):={x|∃j:Fin p, dc < |blockAverage univ (fun w:Vec p=>cut mid (w j)) x| ∨
        (¬omitted (fun i=>x i j) lo mid top h ∧ dc < |(∑i,x i j)/(n:ℝ)|)}
  have dp':0<D:=zero_lt_one.trans_le (logSize_ge_one ..)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have ru:r≤1:=dr.trans du
  have rp:0≤r:=by change 0≤rate n p;unfold rate;positivity
  have m1:1≤m:=(retained_scale_arithmetic (n:=n) (p:=p) cp cu ru).1
  have mp:0<m:=zero_lt_one.trans_le m1
  have mip:0<mid:=by dsimp only [mid];positivity
  have tp:0≤top:=by dsimp only [top];positivity
  have qs:q*mid≤1:=by
    rw [show q*mid=c/m by dsimp only [q,mid];field_simp;ring]
    exact (div_le_one mp).mpr (cu.trans m1)
  have law:((sample P n).tilted (fun x=>∑i,(0:ℝ)*cut top (x i ℓ)))=μ:=by
    simp only [zero_mul,Finset.sum_const_zero];exact tilted_zero _
  have gsmall:G*r≤1:=by
    have rel:(1+|G|)*r≤1:=by
      have id:= (le_div_iff₀ den).mp (show r≤1/(1+|G|) from dr)
      linarith only [id]
    exact (mul_le_mul_of_nonneg_right (by linarith only [le_abs_self G]:G≤1+|G|) rp).trans rel
  have be:μ.real E≤S*r^2+2*p*exp (-3*D):=by
    have d:=raw n p P 0 ℓ data
    dsimp only at d
    simp only [mul_zero,neg_zero,exp_zero,one_mul,abs_zero,zero_mul,zero_add,zero_le_one,
      Finset.sum_const_zero] at d
    have midid:top/m=mid:=by dsimp only [top,mid];ring
    have aeq:(1:ℝ)+3=4:=by norm_num
    rw [show ((fun x:Rows n p=>∑i,(0:ℝ)*cut top (x i ℓ)))=(fun _=>0) by funext x;simp] at law
    rw [law] at d
    have f:=d le_rfl le_rfl ru gsmall
    change μ.real (centeredBandFailure C B κ (top/m) top lo h (M/(top/m)^3+(1+3)*q+top/(n:ℝ)) U D (truncOrder r))≤_ at f
    rw [midid,aeq] at f
    exact f
  have four:0≤top/(n:ℝ):=div_nonneg tp np.le
  have bf:μ.real F≤2*p*exp (-3*D):=by
    have d:=simultaneous_retained_centers (n:=n) P (lo:=lo) (h:=h) data tp (show |(0:ℝ)| *top≤0 by simp) mip tp ℓ qs
    dsimp only at d
    rw [law] at d
    simp only [mul_zero,exp_zero,abs_zero,mul_zero,zero_add] at d
    apply le_trans _ d;apply measureReal_mono
    rintro x ⟨j,b|⟨ret,b⟩⟩
    · exact ⟨j,Or.inl (by dsimp only [dc] at b;linarith only [b,four])⟩
    · exact ⟨j,Or.inr ⟨ret,by dsimp only [dc] at b;linarith only [b]⟩⟩
    exact measure_ne_top _ _
  have R: (p:ℝ)*exp (-3*D)≤r^2:=per_column_exception_budget n p
  exact (measureReal_union_le E F).trans (by linarith only [be,bf,R])

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 18. A common second-order exceptional set for the fitted law -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
open SelfNormalized.WildCube.Leverage (uniform_adaptive cubic_eq)
open SelfNormalized.Specification (matching)

/-- Price of restoring the data columns and their Gaussian counterparts. -/
def restoreCost {n p:ℕ} (ν:ProbabilityMeasure ℝ) (c K e:ℝ) (x:Rows n p) (t:ℝ):ℝ:=
  |actual ν x t-retained ν c x t|+2*supportPrice c (maskCost K e) x

theorem mask_fraction {n p:ℕ} (c S:ℝ) (x:Rows n p):
    supportPrice c S x=S*fraction c x:=by
  classical
  unfold supportPrice fraction lost
  simp only [Set.indicator,Finset.sum_boole];ring

/-- Simultaneous control of the two-sided fitted law at every central
radius. The exceptional probability is of order r². The terms involving
the retained rows still have mean of order r. -/
theorem fine_band {ν:ProbabilityMeasure ℝ} {M κ K B e c:ℝ} (mn:0≤M) (kp:0<κ) (Kp:0<K) (bp:0<B)
    (ep:0<e) (eu:e<1) (cp:0<c) (cu:c≤1/2) (wt₀:matching ν B) :
    ∃ δ C D T J:ℝ,0<J ∧ 0<δ ∧ 0<C ∧ 0≤D ∧ 0<T ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),dataClass P M κ K→
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)→
    rate (k+l) p<δ →
    let n:=k+l; let r:=rate n p
    ∃ (E:Set (Rows n p)) (f:Rows k p→ℝ) (g:Rows l p→ℝ),
      (sample P n).real E ≤ C*r^2 ∧ valid (n:=n) P c e D f ∧ valid (n:=n) P c e D g ∧
      ∀x∉E,∀t,curve A t∈Icc (2*e) (1-2*e) →
        restoreCost ν c K e x t≤J*(fraction c x+r^2) ∧
        |actual ν x t-curve A t| ≤ f (halves k l x).1+g (halves k l x).2+T*r+restoreCost ν c K e x t := by
  have wt:=Move.transfer_weight wt₀
  let U:=saddleEnergyConstant (e/2) κ
  let S:=maskCost K e
  have un:0≤U:=by dsimp only [U,saddleEnergyConstant];positivity
  obtain ⟨C,A₁,δ₁,Cp,Ap,d1,d1u,ex⟩:=band_exception (M:=M) (K:=K) kp cp (cu.trans (by norm_num)) bp.le un
  obtain ⟨δ₂,d2,window⟩:=linear_jitter_window (C:=C) (B:=B) (κ:=κ) (K:=K) ep
  obtain ⟨A₂,C₂,A₂p,C₂p,del⟩:=uniform_adaptive wt₀ mn Kp (show 0<2*e by positivity)
  obtain ⟨d3,h1,_,params⟩:=native_fit_threshold mn cp
  have sp:0<S:=exp_pos _
  let J:=A₂+2*S
  let T:=truncCost K e
  let D:=WCost B C M c κ K e
  have dn:0≤D:=by dsimp only [D,WCost,scatterFactor,chargeCost];positivity
  have tp:0<T:=by dsimp only [T,truncCost];positivity
  refine ⟨min δ₁ (min δ₂ (scatterThreshold M c)),A₁+22+C₂,D,T,J,by positivity,
    lt_min d1 (lt_min d2 d3),by positivity,dn,tp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P A data fac small n r
  obtain ⟨sm1,sm⟩:=lt_min_iff.mp small
  obtain ⟨sm2,sm3⟩:=lt_min_iff.mp sm
  have rp:0<r:=positive_rate n p
  obtain ⟨ru,small',_,_⟩:=params sm3
  obtain ⟨s1,s2,s3⟩:=window r rp.le sm2.le
  let E:=originalLinearBandBad (n:=n) (p:=p) M κ B c C U
  let F:=scalarFitDesignBad (k:=k) (l:=l) (p:=p) M c ∪ bothHalfGramBad P (gramRowClip M)
  obtain ⟨G,_,pg,control⟩:=del n p P A data fac
  rw [cubic_eq] at pg
  let μ:=sample P n
  have pe:μ.real E≤A₁*r^2:=ex n p P data sm1.le
  have pf:μ.real F≤22*r^2:=scalar_and_gram_exception P data cp (cu.trans (by norm_num)) h1 bal₁ bal₂ ru small'
  let w:=fun {h:ℕ}=>total (h:=h) n P A B C M c κ K e
  refine ⟨E∪F∪G,w,w,?_,total_charge (by omega) bal₁ P ν A data wt bp.le fac kp Kp ep eu cp ru,
      total_charge (by omega) bal₂ P ν A data wt bp.le fac kp Kp ep eu cp ru,?_⟩
  · have v:=((measureReal_union_le E F (μ:=μ)).trans (add_le_add pe pf))
    exact ((measureReal_union_le (E∪F) G (μ:=μ)).trans (add_le_add v pg)).trans_eq (by dsimp only [r];ring)
  · intro x good t tc
    have ge:x∉E:=fun h=>good (Or.inl (Or.inl h))
    have gf:x∉F:=fun h=>good (Or.inl (Or.inr h))
    have gg:x∉G:=fun h=>good (Or.inr h)
    constructor
    · have z:=restore_all (c:=c) (control x gg t tc)
      rw [cubic_eq] at z
      unfold restoreCost
      rw [mask_fraction]
      change _≤(A₂+2*S)*(fraction c x+(rate n p)^2)
      apply (add_le_add_right z _).trans
      change A₂*(fraction c x+(rate n p)^2)+2*(S*fraction c x)≤_
      nlinarith only [mul_nonneg sp.le (sq_nonneg (rate n p))]
    have ht:=nonneg_center (by positivity) tc
    have ce:gaussianMaxCDF A t∈Icc e (1-e):=by
      simpa only [mul_div_cancel_left₀ e (by norm_num : (2:ℝ)≠0)] using Move.central_abs A (by positivity) tc
    have cs(s:Orient p):gaussianMaxCDF (factor s A) t∈Icc e (1-e):=by
      simpa only [mul_div_cancel_left₀ e (by norm_num : (2:ℝ)≠0)] using central s A (by positivity) tc
    have b:=linear_bound P ν A data wt bp.le fac kp Kp ep eu cp Cp.le ru s1 s2 s3 x t ht cs ce.1 ge
    have d:=scatter_bound P ν A data wt bp fac Kp ep eu cp mn bal₁ bal₂ sm3 x gf t ce
    apply (abs_sub_le _ (retained ν c x t) _).trans
    apply (add_le_add (le_refl _) ((abs_sub_le _ (linCDF ν c x t) _).trans (add_le_add d b))).trans_eq
    dsimp only [w,total,T,S,n,r,restoreCost];ring

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 19. Simultaneous restoration of both conditional and Gaussian probabilities -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
open SelfNormalized.WildCube.Leverage (uniform_adaptive cubic_eq)
open SelfNormalized.Specification (matching)
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)
variable {n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M K η b ρ c J:ℝ}

def keptGap (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    (c:ℝ) (x:Rows n p) (t:ℝ):ℝ:=
  retained ν c x t-maskCDF (standardArray p) (keepColumns c x) (modulus (correlatedObservation A)) t

/-- Simultaneously at all central radii, restoring the omitted columns
in both distributions perturbs their difference by less than a chosen
multiple of the distance to the Gaussian reference, except on one
set of probability C D³/n. The perturbation is also bounded by a
multiple of the omitted fraction plus D³/n. -/
theorem uniform_restoration {κ:ℝ} (wt:matching ν B) (mn:0≤M) (kp:0<K) (ep:0<η)
    (eu:η<1/2) (bp:0<b) (r0:0≤ρ) (r1:ρ<1) (cp:0<c) (cu:c≤1/8) (jp:0<J):
    ∃C D:ℝ,0<C ∧ 0<D ∧ ∀(n p:ℕ)[NeZero n][NeZero p]
    (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K→projectedGap P 1 b ρ→
    (∀i j,(∑z,A i z*A j z)=WildCountSupport.Specification.correl P i j)→
    ∀s,curve A s∈Icc η (1-η)→
    ∃E:Set (Rows n p),(sample P n).real E≤C*(rate n p)^2 ∧
    ∀x,x∉E→∀t,curve A t∈Icc (η/2) (1-η/2)→
      let d:= |(actual ν x t-curve A t)-keptGap ν A c x t|
      d≤D*(fraction c x+(rate n p)^2) ∧
      J*d<rootDim p* |maximum .absolute x-s|:=by
  let e:=η/2/2
  have ph:=half_pos ep
  have pe:0<e:=half_pos ph
  obtain ⟨A₀,C,ap,cp',g⟩:=uniform_adaptive (κ:=κ) wt mn kp ph
  let S:=maskCost K e
  have sp:0<S:=exp_pos _
  let D:=A₀+2*S
  have dp:0<D:=by dsimp only [D];positivity
  obtain ⟨T,tp,h⟩:=lost_strip bp r0 r1 mn kp ep eu cp cu (mul_pos jp dp).le
  refine ⟨C+T,D,by positivity,dp,?_⟩
  intro n p _ _ P A data gap fac s sc
  obtain ⟨E,_,ce,ok⟩:=g n p P A data fac
  rw [cubic_eq] at ce
  let Z:Set (Rows n p):={x|rootDim p* |maximum .absolute x-s|≤J*D*(fraction c x+(rate n p)^2)}
  have cz:(sample P n).real Z≤T*(rate n p)^2:=h n p P A data gap fac s sc
  refine ⟨E∪Z,((measureReal_union_le ..).trans (add_le_add ce cz)).trans_eq (by ring),?_⟩
  intro x hx t ht d
  have b₁:=restore_all (c:=c) (ok x (fun i=>hx (Or.inl i)) t ht)
  rw [cubic_eq] at b₁
  have b₂:=abs_mask (c:=c) P A data fac kp pe (Move.central_abs A ph ht).1 x
  rw [mask_fraction] at b₂
  have r:d≤D*(fraction c x+(rate n p)^2):=by
    let Y:=maskCDF (standardArray p) (keepColumns c x) (modulus (correlatedObservation A)) t
    have id:d=|(actual ν x t-retained ν c x t)+(Y-curve A t)|:=by
      unfold d keptGap;congr 1;dsimp only [Y];ring
    rw [id]
    apply (abs_add_le ..).trans
    apply (add_le_add b₁ b₂).trans
    change A₀*(fraction c x+(rate n p)^2)+2*(S*fraction c x)≤(A₀+2*S)*(fraction c x+(rate n p)^2)
    nlinarith only [mul_nonneg sp.le (sq_nonneg (rate n p))]
  refine ⟨r,?_⟩
  have z:J*D*(fraction c x+(rate n p)^2)<rootDim p* |maximum .absolute x-s|:=
    lt_of_not_ge fun a=>hx (Or.inr a)
  rw [mul_assoc] at z
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left r jp.le) z

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 20. Both recomputed cutoffs on the same sample -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve fitted wildCDF Parameters Data relaxed cutoff_bracket)
open SelfNormalized.WildCube.Leverage (adaptive control deletion cubic cubic_eq full_control dominates adaptive_price)
open SelfNormalized.Experiments (maximum)
variable {n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ K b ρ:ℝ}

def screen (c:ℝ) (x:Rows n p):Rows n p:=
  fun i j=>if j∈lost c x then 0 else x i j

theorem screen_deletion (c:ℝ) (x:Rows n p):deletion x (screen c x) (lost c x):=by
  constructor
  · intro j hj i;exact (if_neg hj).symm
  · intro j hj i;exact if_pos hj

theorem single_gap [NeZero n] {P:ProbabilityMeasure (Vec p)}
    {S:ℝ} (sp:0<S) (h:Data S M κ K b ρ n P):
    projectedGap P 1 b ρ:=by
  have zn:=log_natCast_nonneg n
  have big:1≤⌈S*(1+log n)⌉₊:=Nat.one_le_ceil_iff.mpr (by positivity)
  exact fun J ne sz=>h.gap J ne (sz.trans big)

/-- On the event of simultaneous adaptive control, one width controls
the whole upper ray starting at the smaller of the two fitted cutoffs. -/
theorem endpoint_ray [NeZero n] [NeZero p] {A:ℝ} {c a:ℝ} {x:Rows n p}
    (ep:0<η) (_eu:η<1/2) (ap:0<A)
    (h:control ν η A x) (ha:a∈Icc η (1-η)):
    ∀t:ℝ,min (fitted ν a x) (fitted ν a (screen c x))≤t→
      |wildCDF ν t (screen c x)-wildCDF ν t x|≤
        ((1+2/η)*A)*(fraction c x+(rate n p)^2):=by
  let y:=screen c x
  let d:=fraction c x+(rate n p)^2
  have dd:0≤d:=by unfold d fraction;positivity
  have del:=screen_deletion c x
  have more:=dominates del ν
  intro t ht
  rw [abs_of_nonneg (sub_nonneg.mpr (more t))]
  change wildCDF ν t y-wildCDF ν t x≤((1+2/η)*A)*d
  by_cases big:η/2≤A*d
  · have l:0≤wildCDF ν t x:=measureReal_nonneg
    have r:wildCDF ν t y≤1:=measureReal_le_one
    have o:1≤2/η*(A*d):=by
      exact (show 1=(2/η)*(η/2) by field_simp).le.trans (mul_le_mul_of_nonneg_left big (by positivity))
    have z:wildCDF ν t y-wildCDF ν t x≤1:=(sub_le_self _ l).trans r
    apply (z.trans o).trans
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg ap.le dd)).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨l,r,left,right,ok⟩:=h
  have bnd(v:ℝ)(lv:l≤v):wildCDF ν v y-wildCDF ν v x≤A*d:=by
    have z:=adaptive_price ok lv (lost c x) del.1
    rw [cubic_eq] at z;exact z
  have lx:wildCDF ν l x<a:=by linarith only [left,ep,ha.1]
  have ly:wildCDF ν l y<a:=by
    have y₁:=sub_le_iff_le_add.mp (bnd l le_rfl)
    exact lt_of_le_of_lt y₁ ((add_lt_add (lt_of_not_ge big) left).trans_le ((add_halves η).le.trans ha.1))
  have rx:a≤wildCDF ν r x:=by linarith only [right,ep,ha.2]
  have ry:a≤wildCDF ν r y:=rx.trans (more r)
  have lt:l≤t:=(le_min (cutoff_bracket ν x lx rx).1 (cutoff_bracket ν y ly ry).1).trans ht
  exact (bnd t lt).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left ap.le (le_add_of_nonneg_right (by positivity))) dd)

def boundary (s:ℝ) (x:Rows n p) [NeZero p]:=rootDim p* |maximum .absolute x-s|

/-- The two conditional CDF differences at both recomputed endpoints
are simultaneously small relative to the distance to a fixed Gaussian
reference point, outside a set of probability O(R). -/
theorem endpoints (h:Parameters ν B η β M κ K b ρ) {c J:ℝ} (cp:0<c) (cu:c≤1/8) (jp:0<J):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p]
    (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ),Data S M κ K b ρ n P→
    (∀i j,(∑z,F i z*F j z)=WildCountSupport.Specification.correl P i j)→
    ∀s,curve F s∈Icc η (1-η)→
    ∃E:Set (Rows n p),(sample P n).real E≤C*relaxed n p ∧
    ∀x,x∉E→∀a∈Icc η (1-η),∀t,
      min (fitted ν a x) (fitted ν a (screen c x))≤t→
      J* |wildCDF ν t (screen c x)-wildCDF ν t x|<boundary s x:=by
  obtain ⟨A,C,S,ap,cp',sp,g⟩:=full_control h
  have ep:=h.eta_pos
  let v:=(1+2/η)*A
  have vp:0<v:=by unfold v;positivity
  obtain ⟨T,tp,bnd⟩:=lost_strip h.freq_pos h.gap_lo h.gap_hi h.moment (h.lower.trans_le h.ordered)
    ep h.eta_lt cp cu (mul_pos jp vp).le
  refine ⟨C+4*T,S,by positivity,sp,?_⟩
  intro n p _ _ P F data fac s cent
  obtain ⟨E,_,pe,ok⟩:=g n p P data
  let Z:Set (Rows n p):={x|boundary s x≤J*v*(fraction c x+(rate n p)^2)}
  have z:(sample P n).real Z≤4*T*relaxed n p:=by
    have a:=bnd n p P F (Move.design data) (single_gap sp data) fac s cent
    exact (a.trans (mul_le_mul_of_nonneg_left (SelfNormalized.WildCube.Replica.budget n p) tp.le)).trans_eq (by ring)
  refine ⟨E∪Z,((measureReal_union_le ..).trans (add_le_add pe z)).trans_eq (by ring),?_⟩
  intro x hx a ha t ht
  have l:=endpoint_ray ep h.eta_lt ap (ok x (fun i=>hx (Or.inl i))) ha t ht
  have h₀:J*v*(fraction c x+(rate n p)^2)<boundary s x:=not_le.mp (fun i=>hx (Or.inr i))
  rw [mul_assoc J v] at h₀
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left l jp.le) h₀

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 21. Left quantiles and strict conditional ranks -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve fitted wildCDF Parameters Data relaxed cutoff_bracket)
open SelfNormalized.WildCube.Leverage (control dominates)
open SelfNormalized.Experiments (maximum)
variable {n p:ℕ} [NeZero n] [NeZero p] {ν:ProbabilityMeasure ℝ} {a c s:ℝ}

theorem quantile_test (ν:ProbabilityMeasure ℝ) (y:Rows n p) {a:ℝ} (ap:0<a) (au:a<1) (m:ℝ):
    m≤fitted ν a y ↔ ∀t:ℝ,t<m→wildCDF ν t y<a:=by
  have low:wildCDF ν (-1) y<a:=by
    rw [actual_eq]
    have empty:{w:Vec n|∀j:Fin p,|column (resample y w) j|≤ -1}=∅:=by
      apply Set.eq_empty_of_subset_empty
      intro w hw
      have h:=(abs_nonneg _).trans (hw (Classical.arbitrary (Fin p)))
      exact False.elim (by norm_num at h)
    unfold actual;rw [empty,measureReal_empty];exact ap
  have high:a≤wildCDF ν (sqrt n) y:=by
    have full:{z:Rows n p|maximum .absolute z≤sqrt n}=Set.univ:=
      Set.eq_univ_of_forall fun z=>(abs_le.mp (SelfNormalized.EmpiricalTube.root_support .absolute z)).2
    simpa [wildCDF,full,SelfNormalized.Experiments.wild] using au.le
  constructor
  · intro ok t lt
    apply lt_of_not_ge;intro bad
    exact not_lt_of_ge (ok.trans (cutoff_bracket ν y low bad).2) lt
  · intro all
    apply le_of_not_gt;intro lt
    obtain ⟨t,u,v⟩:=exists_between lt
    exact not_lt_of_ge (cutoff_bracket ν y (all t v) high).1 u

/-- Strict conditional rank of the observed absolute maximum. Only the
resampled statistic uses the masked array. -/
def leftRank (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p):ℝ:=
  (sample ν n).real {w|maximum .absolute (resample (screen c x) w)<maximum .absolute x}

omit [NeZero n] in
theorem below_rank (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p) {t:ℝ}
    (lt:t<maximum .absolute x):wildCDF ν t (screen c x)≤leftRank ν c x:=by
  rw [actual_eq]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw
  have gt:maximum .absolute (resample (screen c x) w)≤t:=
    (SelfNormalized.Experiments.maximum_le_iff ..).mpr hw
  exact gt.trans_lt lt

omit [NeZero n] in
theorem rank_upper (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p) {v:ℝ} (vn:0≤v)
    (upper:∀t:ℝ,t<maximum .absolute x→wildCDF ν t (screen c x)≤v):leftRank ν c x≤v:=by
  let m:=maximum .absolute x
  let Y:=fun w=>maximum .absolute (resample (screen c x) w)
  let t:=fun i:ℕ=>m-1/((i:ℝ)+1)
  let E:=fun i:ℕ=>{w|Y w≤t i}
  have lt(i):t i<m:=sub_lt_self _ (by positivity)
  have mono:Monotone E:=by
    intro i j ij w hw
    have a:t i≤t j:=sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (by exact_mod_cast ij : (i:ℝ)≤j) 1)) _
    exact le_trans (show Y w≤t i from hw) a
  have eq:{w|Y w<m}=⋃i,E i:=by
    ext w
    constructor
    · intro h
      obtain ⟨i,hi⟩:=exists_nat_one_div_lt (sub_pos.mpr (show Y w<m from h))
      exact Set.mem_iUnion.mpr ⟨i,show Y w≤t i from by dsimp only [t];linarith only [hi]⟩
    · intro h;obtain ⟨i,hi⟩:=Set.mem_iUnion.mp h
      exact (show Y w≤t i from hi).trans_lt (lt i)
  change (sample ν n).real {w|Y w<m}≤v
  rw [eq,measureReal_def,mono.measure_iUnion]
  apply ENNReal.toReal_le_of_le_ofReal vn
  apply iSup_le;intro i
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) vn).mpr
  have a:=upper (t i) (lt i)
  rw [actual_eq] at a
  have id:E i={w|∀j,|column (resample (screen c x) w) j|≤t i}:=by
    ext w;exact SelfNormalized.Experiments.maximum_le_iff _ _ _
  rw [id];exact a

theorem rank_test (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p) (ap:0<a) (au:a<1):
    leftRank ν c x<a→maximum .absolute x≤fitted ν a x:=by
  intro h;apply (quantile_test ν x ap au _).mpr
  intro t lt
  exact ((dominates (screen_deletion c x) ν t).trans (below_rank ν c x lt)).trans_lt h

theorem rank_test_upper (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p) (ap:0<a) (au:a<1)
    {e:ℝ} (en:0≤e)
    (ray:∀t,min (fitted ν a x) (fitted ν a (screen c x))≤t→
      |wildCDF ν t (screen c x)-wildCDF ν t x|≤e)
    (ok:maximum .absolute x≤fitted ν a x):
    leftRank ν c x≤a+e:=by
  apply rank_upper ν c x (add_nonneg ap.le en)
  intro t lt
  by_cases good:t<fitted ν a (screen c x)
  · exact ((quantile_test ν (screen c x) ap au _).mp le_rfl t good).le.trans (le_add_of_nonneg_right en)
  have b:=(abs_le.mp (ray t ((min_le_right ..).trans (not_lt.mp good)))).2
  have u:=(quantile_test ν x ap au _).mp ok t lt
  exact (sub_le_iff_le_add.mp b).trans ((add_le_add_left u.le e).trans_eq (add_comm _ _))

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 22. Measurability and size of the rank correction -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve fitted wildCDF Parameters Data relaxed)
open SelfNormalized.Experiments (maximum)
variable {n p:ℕ}
theorem fraction_charge [NeZero n] [NeZero p] {c M:ℝ} (cp:0<c) (cu:c≤1/8)
    (mn:0≤M)
    (Q:ProbabilityMeasure (Vec p)) (m:fourthClass Q M):
    Charge (sample Q n) (fraction c) ((1+deletionConstant M c)*(rate n p)^2):=by
  let μ:=sample Q n
  let F:=fun j:Fin p=>(omittedColumn (n:=n) c j).indicator (fun _=>(1:ℝ))
  have fm(j):Measurable (F j):=measurable_const.indicator (omittedColumn_measurable _ _)
  have fi(j):Integrable (F j) μ:=(integrable_const _).indicator (omittedColumn_measurable _ _)
  have fn(j)(x):0≤F j x:=Set.indicator_nonneg (fun _ _=>zero_le_one) _
  let v:=(1+deletionConstant M c)*(rate n p)^2
  have b(j): (∫x,F j x ∂μ)≤v:=by
    dsimp only [F]
    rw [integral_indicator (omittedColumn_measurable _ _),setIntegral_const,smul_eq_mul,mul_one]
    by_cases ru:rate n p≤1
    · have z:=omitted_column_rate Q j cp (cu.trans (by norm_num)) ru (m j).1 (m j).2
      exact z.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
    · have nn:0≤deletionConstant M c:=by unfold deletionConstant;positivity
      exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right nn)
        (one_le_pow₀ (le_of_not_ge ru)))
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have eq:fraction (n:=n) (p:=p) c=(fun x=>(∑j,F j x)/(p:ℝ)):=by
    classical
    funext x;unfold fraction lost F
    simp only [Set.indicator,Finset.sum_boole]
  rw [eq]
  refine ⟨(Finset.measurable_sum _ fun i _=>fm i).div_const _,
    fun x=>div_nonneg (Finset.sum_nonneg fun i _=>fn i x) pp.le,
    (integrable_finset_sum _ fun i _=>fi i).div_const _,?_⟩
  change (∫x,(∑j,F j x)/(p:ℝ) ∂μ)≤v
  rw [integral_div,integral_finset_sum _ (fun j _=>fi j)]
  apply (div_le_iff₀ pp).mpr
  have r:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>b j
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm v] using r


theorem screen_meas (c:ℝ):Measurable (screen (n:=n) (p:=p) c):=by
  apply measurable_pi_lambda;intro i
  apply measurable_pi_lambda;intro j
  have m:MeasurableSet {x:Rows n p|j∈lost c x}:=by
    simp only [mem_lost,Set.setOf_mem_eq]
    exact omittedColumn_measurable _ _
  exact Measurable.ite m measurable_const ((measurable_pi_apply j).comp (measurable_pi_apply i))

theorem rank_meas [NeZero p] (ν:ProbabilityMeasure ℝ) (c:ℝ):
    Measurable (leftRank (p:=p) (n:=n) ν c):=by
  let X:=fun x:Rows n p=>maximum .absolute x
  have xm:Measurable X:=SelfNormalized.TwoRunLaws.absolute_max_measurable
  have sm:Measurable (screen (n:=n) (p:=p) c):=screen_meas c
  have m:Measurable (fun z:Rows n p×Vec n=>resample (screen c z.1) z.2):=by
    unfold resample;fun_prop
  have ms:MeasurableSet {z:Rows n p×Vec n|X (resample (screen c z.1) z.2)<X z.1}:=
    measurableSet_lt (xm.comp m) (xm.comp measurable_fst)
  exact (measurable_measure_prodMk_left (ν:=sample ν n) ms).ennreal_toReal

def tolerance [NeZero p] (A J c s:ℝ) (x:Rows n p):ℝ:=
  min (A*(fraction c x+(rate n p)^2)) (boundary s x/J)

theorem width [NeZero n] [NeZero p] {M A J c:ℝ} (cp:0<c) (cu:c≤1/8)
    (mn:0≤M) (ap:0<A) (jp:0<J) (s:ℝ) (Q:ProbabilityMeasure (Vec p)) (m:fourthClass Q M):
    Charge (sample Q n) (tolerance A J c s) (A*(2+deletionConstant M c)*(rate n p)^2):=by
  have h:=((fraction_charge (n:=n) cp cu mn Q m).shift (sq_nonneg (rate n p))).mul ap.le
  have bm:Measurable (fun x:Rows n p=>boundary s x/J):=by
    exact ((SelfNormalized.TwoRunLaws.absolute_max_measurable.sub_const s).abs.const_mul _).div_const _
  have bn(x:Rows n p):0≤boundary s x/J:=div_nonneg
    (mul_nonneg (root_pos _).le (abs_nonneg _)) jp.le
  have gm:Measurable (tolerance (p:=p) (n:=n) A J c s):=h.meas.min bm
  have gn(x:Rows n p):0≤tolerance A J c s x:=le_min (h.nn x) (bn x)
  have gi:Integrable (tolerance A J c s) (sample Q n):=by
    apply h.int.mono' gm.aestronglyMeasurable;filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (gn x)];exact min_le_left ..
  exact ⟨gm,gn,gi,((integral_mono gi h.int (fun _=>min_le_left ..)).trans h.est).trans_eq (by ring)⟩

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 23. Coverage bounds involving only the retained rank -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (curve fitted wildCDF Parameters Data relaxed signedError)
open SelfNormalized.WildCube.Leverage (full_control)
open SelfNormalized.Experiments (maximum)
variable {n p:ℕ} {ν:ProbabilityMeasure ℝ} {B η β M κ K b ρ:ℝ}

def price (A c:ℝ) (x:Rows n p):ℝ:=A*(fraction c x+(rate n p)^2)
theorem price_bound [NeZero n] [NeZero p] {A c:ℝ} (ap:0<A) (cp:0<c) (cu:c≤1/8)
    (mn:0≤M) (P:ProbabilityMeasure (Vec p)) (m:fourthClass P M):
    Charge (sample P n) (price A c) (A*(2+deletionConstant M c)*(rate n p)^2):=by
  have h:=((fraction_charge (n:=n) cp cu mn P m).shift (sq_nonneg (rate n p))).mul ap.le
  exact ⟨h.meas,h.nn,h.int,h.est.trans_eq (by ring)⟩

def lowerError [NeZero p] (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (n:ℕ) (c a:ℝ):ℝ:=
  (sample P n).real {x|leftRank ν c x<a}-a
def upperError [NeZero p] (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (n:ℕ) (c a:ℝ) (w:Rows n p→ℝ):ℝ:=
  (sample P n).real {x|leftRank ν c x≤a+w x}-a

theorem lower [NeZero n] [NeZero p] (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (c:ℝ) {a:ℝ} (ap:0<a) (au:a<1):
    lowerError ν P n c a≤signedError ν n P a:=by
  change (sample P n).real _-a≤(sample P n).real {x|maximum .absolute x≤fitted ν a x}-a
  apply sub_le_sub_right
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx; exact rank_test ν c x ap au hx

theorem upper [NeZero n] [NeZero p] (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (c:ℝ) {a:ℝ} (ap:0<a) (au:a<1) {z:ℝ} (E:Set (Rows n p)) (pe:(sample P n).real E≤z)
    (w:Rows n p→ℝ) (nn:∀x,0≤w x)
    (est:∀x,x∉E→∀t,min (fitted ν a x) (fitted ν a (screen c x))≤t→
       |wildCDF ν t (screen c x)-wildCDF ν t x|≤w x):
    signedError ν n P a≤upperError ν P n c a w+z:=by
  let F:Set (Rows n p):={x|maximum .absolute x≤fitted ν a x}
  let U:Set (Rows n p):={x|leftRank ν c x≤a+w x}
  have sub:F⊆U∪E:=by
    intro x hx
    by_cases e:x∈E
    · exact Or.inr e
    · exact Or.inl (rank_test_upper ν c x ap au (nn x) (est x e) hx)
  have q:=(measureReal_mono (μ:=sample P n) sub).trans ((measureReal_union_le ..).trans (add_le_add_left pe _))
  change (sample P n).real F-a≤(sample P n).real U-a+z
  exact (sub_le_sub_right q a).trans_eq (by ring)

/-- The conditional ranks use the observed maximum of the entire array.
The upper correction is bounded in mean by C D³/n, and can at the same
time be capped by any fixed multiple of the observed distance from s. -/
theorem retained_sandwich (h:Parameters ν B η β M κ K b ρ) {c J:ℝ} (cp:0<c) (cu:c≤1/8) (jp:0<J):
    ∃A C S:ℝ,0<A ∧ 0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p]
    (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ),Data S M κ K b ρ n P→
    (∀i j,(∑z,F i z*F j z)=WildCountSupport.Specification.correl P i j)→
    ∀s,curve F s∈Icc η (1-η)→
    Charge (sample P n) (tolerance A J c s) (A*(2+deletionConstant M c)*(rate n p)^2) ∧
    ∀a∈Icc η (1-η),
      lowerError ν P n c a ≤ signedError ν n P a ∧
      signedError ν n P a ≤ upperError ν P n c a (tolerance A J c s)+C*relaxed n p:=by
  obtain ⟨V,T,S,vp,tp,sp,g⟩:=full_control h
  obtain ⟨C,Y,cp',yp,f⟩:=endpoints h cp cu jp
  have ep:=h.eta_pos
  let A:=(1+2/η)*V
  have ap:0<A:=by unfold A;positivity
  refine ⟨A,T+C,max S Y,ap,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ P F data fac s cent
  obtain ⟨E,_,pe,ctl⟩:=g n p P (data.restrict (le_max_left ..))
  obtain ⟨Z,pz,strip⟩:=f n p P F (data.restrict (le_max_right ..)) fac s cent
  have m:fourthClass P M:=fun j=>((Move.design data).1 j).2.2
  have z:=width (n:=n) cp cu h.moment ap jp s P m
  refine ⟨z,?_⟩
  intro a ha
  have a₀:=ep.trans_le ha.1
  have a₁:a<1:=by linarith only [ha.2,ep]
  refine ⟨lower ν P c a₀ a₁,upper ν P c a₀ a₁ (E∪Z)
    (((measureReal_union_le ..).trans (add_le_add pe pz)).trans_eq (by ring)) _ z.nn ?_⟩
  intro x hx t ht
  have b₁:=endpoint_ray ep h.eta_lt vp (ctl x (fun i=>hx (Or.inl i))) ha t ht
  have b₂:=strip x (fun i=>hx (Or.inr i)) a ha t ht
  exact le_min b₁ ((le_div_iff₀ jp).mpr ((mul_comm ..).le.trans b₂.le))

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 24. An integral bound for a moving interval -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 2400000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

/-- Probability of an interval with a sample-dependent right endpoint
and a sample-dependent length. -/
def slice {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (z w:Ω→ℝ) (t:ℝ):ℝ:=
  μ.real {x|t∈Icc (z x-w x) (z x)}

theorem area {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {z w:Ω→ℝ} {d:ℝ} (zm:Measurable z) (wc:Charge μ w d) (l r:ℝ):
    IntegrableOn (slice μ z w) (Icc l r) ∧ (∫t in Icc l r, slice μ z w t)≤d:=by
  let τ:Measure ℝ:=volume.restrict (Icc l r)
  haveI:IsFiniteMeasure τ:=by dsimp only [τ];infer_instance
  let E:=fun t:ℝ=>{x|t∈Icc (z x-w x) (z x)}
  let F:=fun (t:ℝ) (x:Ω)=>(E t).indicator (fun _=>(1:ℝ)) x
  have me(t):MeasurableSet (E t):=(measurableSet_le (zm.sub wc.meas) measurable_const).inter
    (measurableSet_le measurable_const zm)
  have ft(t):slice μ z w t=∫x,F t x ∂μ:=by
    dsimp only [F];rw [integral_indicator (me t),setIntegral_const,smul_eq_mul,mul_one];rfl
  have ftx(x): (∫t,F t x ∂τ)≤w x:=by
    let S:=Icc (z x-w x) (z x)
    have eq:(fun t=>F t x)=S.indicator (fun _=>(1:ℝ)):=by
      ext t;by_cases a:t∈S
      · have b:x∈E t:=a;dsimp only [F];rw [Set.indicator_of_mem a,Set.indicator_of_mem b]
      · have b:x∉E t:=a;dsimp only [F];rw [Set.indicator_of_not_mem a,Set.indicator_of_not_mem b]
    rw [eq,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]
    unfold τ;rw [measureReal_restrict_apply measurableSet_Icc]
    have v:volume.real S=w x:=by
      unfold S;rw [Real.volume_real_Icc,sub_sub_cancel,max_eq_left (wc.nn x)]
    exact (measureReal_mono Set.inter_subset_left (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)).trans_eq v
  have joint:Integrable (Function.uncurry F) (τ.prod μ):=by
    let U:Set (ℝ×Ω):={y|y.1∈Icc (z y.2-w y.2) (z y.2)}
    have um:MeasurableSet U:=(measurableSet_le ((zm.sub wc.meas).comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (zm.comp measurable_snd))
    have eq:Function.uncurry F=U.indicator (fun _=>(1:ℝ)):=by
      ext y;by_cases a:y∈U
      · have b:y.2∈E y.1:=a;simp only [Function.uncurry,F,Set.indicator_of_mem a,Set.indicator_of_mem b]
      · have b:y.2∉E y.1:=a;simp only [Function.uncurry,F,Set.indicator_of_not_mem a,Set.indicator_of_not_mem b]
    rw [eq];exact (integrable_const _).indicator um
  rw [show slice μ z w=(fun t=>∫x,F t x ∂μ) from funext ft]
  refine ⟨joint.integral_prod_left,?_⟩
  change (∫t,∫x,F t x ∂μ ∂τ)≤d
  rw [integral_integral_swap joint]
  exact (integral_mono joint.integral_prod_right wc.int ftx).trans wc.est

theorem slice_dom {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (z w:Ω→ℝ) (t:ℝ):
    μ.real {x|z x≤t+w x} ≤ μ.real {x|z x<t}+slice μ z w t:=by
  apply le_trans _ (measureReal_union_le {x|z x<t} {x|t∈Icc (z x-w x) (z x)})
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  rcases lt_or_ge (z x) t with a|a
  · exact Or.inl a
  exact Or.inr ⟨sub_le_iff_le_add.mpr hx,a⟩

end OrdinaryWildThreeHalves.FineStrip
end
end

/-! ## 25. The integrated change in actual coverage -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.FineStrip
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided
set_option maxHeartbeats 360000

open SelfNormalized.Specification (projectedGap)
open SelfNormalized (Cramer.phi)

open SelfNormalized.WildCube (fitted Parameters Data relaxed signedError)
open SelfNormalized.WildCube.Leverage (full_control dominates)
open SelfNormalized.Experiments (maximum)
variable {n p:ℕ} [NeZero n] [NeZero p] {ν:ProbabilityMeasure ℝ} {B η β M κ K b ρ:ℝ}

def acceptAt (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (Y:Rows n p→Rows n p)
    (a:ℝ):ℝ:=(sample P n).real {x|maximum .absolute x≤fitted ν a (Y x)}

theorem accept_increasing (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (Y:Rows n p→Rows n p)
    (ep:0<η):MonotoneOn (acceptAt (n:=n) ν P Y) (Icc η (1-η)):=by
  intro a ha t ht le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  have au:a<1:=by linarith only [ep,ha.2]
  have tu:t<1:=by linarith only [ep,ht.2]
  apply (quantile_test ν (Y x) (ep.trans_le ht.1) tu _).mpr
  have ok:=(quantile_test ν (Y x) (ep.trans_le ha.1) au (maximum .absolute x)).mp hx
  exact fun v hv=>(ok v hv).trans_le le

def increment (ν:ProbabilityMeasure ℝ) (n:ℕ) (P:ProbabilityMeasure (Vec p)) (c a:ℝ):ℝ:=
  acceptAt (n:=n) ν P id a-acceptAt (n:=n) ν P (screen c) a

theorem comparison (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (c:ℝ)
    {a:ℝ} (ap:0<a) (au:a<1):
    0≤ increment ν n P c a ∧ increment ν n P c a≤signedError ν n P a-lowerError ν P n c a:=by
  have h₁:acceptAt (n:=n) ν P (screen c) a≤acceptAt (n:=n) ν P id a:=by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    apply (quantile_test ν x ap au _).mpr
    intro v lv
    have q:=(quantile_test ν (screen c x) ap au (maximum .absolute x)).mp hx v lv
    exact lt_of_le_of_lt (dominates (screen_deletion c x) ν v) q
  have h₂:(sample P n).real {x|leftRank ν c x<a}≤acceptAt (n:=n) ν P (screen c) a:=by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    apply (quantile_test ν (screen c x) ap au _).mpr
    intro v lv;exact lt_of_le_of_lt (below_rank ν c x lv) hx
  refine ⟨sub_nonneg.mpr h₁,?_⟩
  change acceptAt (n:=n) ν P id a-_≤(acceptAt (n:=n) ν P id a-a)-((sample P n).real {x|leftRank ν c x<a}-a)
  rw [sub_sub_sub_cancel_right];exact sub_le_sub_left h₂ _

/-- The exact coverage increment from restoring all discarded columns
is nonnegative. Its integral over the entire central range of nominal
levels is of second order. This statement is about the increment. -/
theorem integrated_restoration (h:Parameters ν B η β M κ K b ρ) {c:ℝ} (cp:0<c) (cu:c≤1/8):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
    Data S M κ K b ρ n P→
    (∀a∈Icc η (1-η),0≤ increment ν n P c a) ∧
    IntegrableOn (increment ν n P c) (Icc η (1-η)) ∧
    (∫a in Icc η (1-η), |increment ν n P c a|)≤C*relaxed n p:=by
  obtain ⟨V,T,S,vp,tp,sp,g⟩:=full_control h
  have ep:=h.eta_pos
  have mn:=h.moment
  let A:=(1+2/η)*V
  have ap:0<A:=by unfold A;positivity
  let U:=A*(2+deletionConstant M c)
  have un:0≤U:=by unfold U deletionConstant;positivity
  refine ⟨4*U+T,S,by positivity,sp,?_⟩
  intro n p _ _ P data
  let μ:=sample P n
  let I:=Icc η (1-η)
  let w:=price (p:=p) (n:=n) A c
  let z:=leftRank (p:=p) (n:=n) ν c
  let D:=T*relaxed n p
  have dp:0≤D:=mul_nonneg tp.le (SelfNormalized.WildCube.relaxed_nonneg (NeZero.pos _) (NeZero.pos _))
  obtain ⟨E,_,pe,ctl⟩:=g n p P data
  have m:fourthClass P M:=fun j=>((Move.design data).1 j).2.2
  have wc:Charge μ w (U*(rate n p)^2):=price_bound ap cp cu mn P m
  obtain ⟨si,se⟩:=area μ (rank_meas ν c) wc η (1-η)
  have ai:IntegrableOn (increment ν n P c) I:=
    (MonotoneOn.integrableOn_isCompact isCompact_Icc (accept_increasing (n:=n) ν P id ep)).sub
      (MonotoneOn.integrableOn_isCompact isCompact_Icc (accept_increasing (n:=n) ν P (screen c) ep))
  have point(a:ℝ)(ha:a∈I):0≤ increment ν n P c a ∧
      |increment ν n P c a|≤slice μ z w a+D:=by
    have a₀:=ep.trans_le ha.1
    have a₁:a<1:=by linarith only [ha.2,ep]
    have θ:=comparison (n:=n) P ν c a₀ a₁
    have ub:=upper ν P c a₀ a₁ E pe w wc.nn (fun x hx=>endpoint_ray ep h.eta_lt vp (ctl x hx) ha)
    have h₁:=slice_dom μ z w a
    have h₂:upperError ν P n c a w≤lowerError ν P n c a+slice μ z w a:=by
      exact (sub_le_sub_right h₁ a).trans_eq (by unfold lowerError;dsimp only [μ,z];ring)
    refine ⟨θ.1,?_⟩;rw [abs_of_nonneg θ.1]
    change signedError ν n P a≤upperError ν P n c a w+D at ub
    linarith only [θ.2,ub,h₂]
  refine ⟨fun a ha=>(point a ha).1,ai,?_⟩
  have ci:IntegrableOn (fun _:ℝ=>D) I:=integrable_const _
  have z₀:(∫_ in I,D)≤D:=by
    rw [setIntegral_const,smul_eq_mul]
    have h₁:volume.real I≤1:=by
      unfold I;rw [Real.volume_real_Icc];exact max_le (by linarith) zero_le_one
    exact mul_le_of_le_one_left dp h₁
  have sum:=integral_mono_ae ai.abs (si.add ci) (by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=I) measurableSet_Icc] with a ha
    exact (point a ha).2)
  apply sum.trans
  apply (integral_add si ci).le.trans
  have r:=SelfNormalized.WildCube.Replica.budget n p
  exact (add_le_add (se.trans (mul_le_mul_of_nonneg_left r un)) z₀).trans_eq (by dsimp only [D];ring)

end OrdinaryWildThreeHalves.FineStrip
end
end
