/-
  §8.13.1 crossing at rate D²/n: the two-half crossing of one observed column at Gaussian height,
  with no `1/√N` floor. Replaces Debraj's `relative_strip_at_cut` + `observed_two_half_at_cut`
  (whose floors were the scatter event and the Esseen `1/√N`) by
  `strip_two_tilt` (two diagonal tilts) + `same_data_cramer` (floor `ρ'^{N/3}` under (C)).
-/
import SelfNormalized.Section813StripRatio

noncomputable section

open MeasureTheory Real ProbabilityTheory

namespace OrdinaryWildThreeHalves
namespace Section813

/-- One row of the combined tilt. -/
def rowG {p:ℕ} (a β σ h:ℝ) (j:Fin p) (y:Vec p):ℝ:=a*cut h (y j)+σ*β*(cut h (y j)^2-1)

theorem rowG_measurable {p:ℕ} (a β σ h:ℝ) (j:Fin p) : Measurable (rowG a β σ h j):=by
  unfold rowG
  exact (measurable_const.mul ((cut_measurable h).comp (measurable_pi_apply j))).add
    (measurable_const.mul ((((cut_measurable h).comp (measurable_pi_apply j)).pow_const 2).sub_const 1))

theorem rowTilt_congr {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) {L:ℝ} {f g:α→ℝ}
    (hfg:f=g) (fm:Measurable f) (gm:Measurable g) (cf:∀x,|f x|≤L) (cg:∀x,|g x|≤L) :
    rowTilt P f fm cf=rowTilt P g gm cg:=by subst hfg;rfl

/-- The product mgf of the combined tilt. -/
theorem twoTilt_mgf {n p:ℕ} (P:ProbabilityMeasure (Vec p)) {M κ K h a β σ L:ℝ}
    (data:dataClass P M κ K) (j:Fin p) (hh:0<h)
    (lev:∀y:ℝ,|a*cut h y+σ*β*(cut h y^2-1)|≤L) :
    (∫x,exp (twoTilt (n:=n) a β σ h j x) ∂sample P n)≤
      exp ((n:ℝ)*(a ^ 2 / 2 + |a| * (M / h ^ 3) + |σ * β| * (M / h ^ 2) +
        (2 * |a| * |σ * β| + (σ * β) ^ 2 / 2 + 4 * ((4 + exp 1) * exp L) *
          (|a| ^ 3 + |σ * β| ^ 3 * (h ^ 2 + 1))) * (1 + M))):=by
  have row:=cut_quad_mgf P data j hh (a:=a) (b:=σ*β) lev
  have e:(fun x:Rows n p=>exp (twoTilt a β σ h j x))=fun x=>∏i,exp (rowG a β σ h j (x i)):=by
    funext x;unfold twoTilt;rw [Real.exp_sum];rfl
  rw [e]
  have pr:=pi_prod_integral_gen (P:Measure (Vec p)) (m:=n) (fun _ y=>exp (rowG a β σ h j y))
  change (∫w,∏i,exp (rowG a β σ h j (w i)) ∂sample P n)=_ at pr
  rw [pr,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun _=>(exp_pos _).le) row _

/-- Second moment of the normalized combined tilt. -/
theorem rowG_sq {p:ℕ} (P:ProbabilityMeasure (Vec p)) {M κ K h a β σ:ℝ}
    (data:dataClass P M κ K) (j:Fin p) (hh:0≤h) (an:0≤a) (bn:0≤β) (θp:0<a+β) (hσ:σ=1 ∨ σ=-1) :
    Integrable (fun y=>(rowG a β σ h j y/(a+β))^2) (P:Measure (Vec p)) ∧
    (∫y,(rowG a β σ h j y/(a+β))^2 ∂(P:Measure (Vec p)))≤2*(M+1):=by
  set θ:=a+β
  have s2:σ^2=1:=by rcases hσ with h|h <;> subst h <;> norm_num
  have Mn:0≤M:=(integral_nonneg (μ:=(P:Measure (Vec p))) (fun x=>show 0≤x j^4 by positivity)).trans (data.1 j).2.2.2
  have fm:Measurable (fun y=>(rowG a β σ h j y/θ)^2):=((rowG_measurable a β σ h j).div_const _).pow_const 2
  have cb(y:Vec p):|cut h (y j)|≤h:=abs_cut_cap hh _
  have bd(y:Vec p):(rowG a β σ h j y/θ)^2≤((a*h+β*(h^2+1))/θ)^2:=by
    rw [div_pow,div_pow];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply sq_le_sq'
    · unfold rowG
      have c2:=sq_le_sq' (abs_le.mp (cb y)).1 (abs_le.mp (cb y)).2
      have q:=abs_le.mp (cb y)
      rcases hσ with h1|h1 <;> subst h1 <;> nlinarith [sq_nonneg (cut h (y j))]
    · unfold rowG
      have c2:=sq_le_sq' (abs_le.mp (cb y)).1 (abs_le.mp (cb y)).2
      have q:=abs_le.mp (cb y)
      rcases hσ with h1|h1 <;> subst h1 <;> nlinarith [sq_nonneg (cut h (y j))]
  have fi:Integrable (fun y=>(rowG a β σ h j y/θ)^2) (P:Measure (Vec p)):=
    int_bdd _ fm (V:=((a*h+β*(h^2+1))/θ)^2) fun y=>by rw [abs_of_nonneg (sq_nonneg _)];exact bd y
  refine ⟨fi,?_⟩
  have pt(y:Vec p):(rowG a β σ h j y/θ)^2≤(2*a^2*(y j)^2+2*β^2*((y j)^4+1))/θ^2:=by
    rw [div_pow];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have c1:cut h (y j)^2≤(y j)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le h (y j)) 2
    have c4:(cut h (y j)^2-1)^2≤(y j)^4+1:=by nlinarith [sq_nonneg (cut h (y j)),sq_nonneg (y j)]
    unfold rowG
    have:=sq_nonneg (a*cut h (y j)-σ*β*(cut h (y j)^2-1))
    have e1:(σ*β*(cut h (y j)^2-1))^2=β^2*(cut h (y j)^2-1)^2:=by rw [mul_pow,mul_pow,s2];ring
    have e2:(a*cut h (y j))^2=a^2*cut h (y j)^2:=by ring
    have k1:=mul_le_mul_of_nonneg_left c1 (sq_nonneg a)
    have k2:=mul_le_mul_of_nonneg_left c4 (sq_nonneg β)
    nlinarith [e1,e2,k1,k2,this]
  have x2i:Integrable (fun y:Vec p=>(y j)^2) (P:Measure (Vec p)):=by
    apply ((data.1 j).2.2.1.add (integrable_const (1:ℝ))).mono' (((measurable_pi_apply j).pow_const 2).aestronglyMeasurable)
    apply Filter.Eventually.of_forall;intro y;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];change y j^2≤y j^4+1;nlinarith only [sq_nonneg (y j^2-1/2)]
  have gi:Integrable (fun y:Vec p=>(2*a^2*(y j)^2+2*β^2*((y j)^4+1))/θ^2) (P:Measure (Vec p)):=
    ((x2i.const_mul _).add (((data.1 j).2.2.1.add (integrable_const 1)).const_mul _)).div_const _
  have m1:=integral_mono fi gi pt
  have ev:(∫y:Vec p,(2*a^2*(y j)^2+2*β^2*((y j)^4+1))/θ^2 ∂(P:Measure (Vec p)))=
      (2*a^2*1+2*β^2*((∫y,(y j)^4 ∂(P:Measure (Vec p)))+1))/θ^2:=by
    rw [MeasureTheory.integral_div,integral_add (f:=fun y:Vec p=>2*a^2*(y j)^2) (g:=fun y:Vec p=>2*β^2*((y j)^4+1))
      (x2i.const_mul _) (((data.1 j).2.2.1.add (integrable_const 1)).const_mul _),
      MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,
      integral_add (f:=fun y:Vec p=>(y j)^4) (g:=fun _=>(1:ℝ)) (data.1 j).2.2.1 (integrable_const 1),(data.1 j).2.1]
    simp
  rw [ev] at m1
  refine m1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have m4:=(data.1 j).2.2.2
  have k1:=mul_le_mul_of_nonneg_left m4 (sq_nonneg β)
  have k2:=mul_nonneg (mul_nonneg an bn) (show 0≤M+1 by linarith)
  have k3:=mul_nonneg Mn (sq_nonneg a)
  have th:θ^2=a^2+2*a*β+β^2:=by simp only [θ];ring
  nlinarith [k1,k2,k3,th]

/-- `same_data_cramer` for the combined tilt `rowG`. -/
theorem same_data_rowG {k l n p:ℕ} [NeZero k] [NeZero l] [NeZero n]
    (sizes:n=k+l) (bal₁:n≤3*k) (bal₂:n≤3*l)
    (P:ProbabilityMeasure (Vec p)) {M κ K a β σ h L:ℝ} (data:dataClass P M κ K) (j:Fin p)
    (hh:0≤h) (an:0≤a) (bn:0≤β) (θp:0<a+β) (hσ:σ=1 ∨ σ=-1)
    (cap:∀y,|rowG a β σ h j y|≤L) {s d b ρ:ℝ} (dn:0≤d) (hb:0<b)
    (hcr:∀t,b≤|t|→‖∫y,Complex.exp (↑(t*WildTangentStrip.tangentValue (s/(2*sqrt n)) (y j))*Complex.I)
        ∂(P:Measure (Vec p))‖ ≤ ρ)
    (hρ0 : 0 ≤ ρ) (hρ' : ρ + 2 * exp (2 * L) * (∫ x, |rowG a β σ h j x| ∂(P : Measure (Vec p))) < 1)
    (w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x) :
    let Q:=rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap
    let ρ':=ρ+2*exp (2*L)*∫x,|rowG a β σ h j x| ∂(P:Measure (Vec p))
    let Kc:=48/43*(√3*√(π/((1-ρ'^2)/(8*b^2))))
    let S:=6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a+β| *((M+1+2*(M+1))/2))^2
    let W:=fun x:Rows (k+l) p=>w₁ (WildTangentStrip.halves k l x).1+w₂ (WildTangentStrip.halves k l x).2
    Integrable w₁ (sample Q k) → Integrable w₂ (sample Q l) →
    (sample Q (k+l)).real {x| |column x j-s|≤W x ∧ W x≤d}≤
      Kc*(3*((∫x,w₁ x ∂sample Q k)+(∫y,w₂ y ∂sample Q l))+4*(|s|+d)*S)+
        2*(96/43*(ρ'^k+ρ'^l)):=by
  intro Q ρ' Kc S W wi₁ wi₂
  set v:=fun y=>rowG a β σ h j y/(a+β) with hv
  have vm:Measurable v:=(rowG_measurable a β σ h j).div_const _
  have hpt:∀y,(a+β)*v y=rowG a β σ h j y:=fun y=>by simp only [hv];field_simp
  have hfun:(fun y=>(a+β)*v y)=rowG a β σ h j:=funext hpt
  have cap':∀y,|(a+β)*v y|≤L:=fun y=>by rw [hpt];exact cap y
  have hQ:rowTilt P (fun y=>(a+β)*v y) (measurable_const.mul vm) cap'=Q:=
    rowTilt_congr P hfun _ _ cap' cap
  have sq:=rowG_sq P data j hh an bn θp hσ
  have hρ'':ρ+2*exp (2*L)*(∫x,|(a+β)*v x| ∂(P:Measure (Vec p)))<1:=by simpa only [hpt] using hρ'
  have X:=same_data_cramer sizes bal₁ bal₂ P data v vm sq.1 sq.2 cap' j dn hb hcr hρ0 hρ'' w₁ w₂ wm₁ wm₂ wn₁ wn₂
  simp only at X
  rw [hQ] at X
  simp only [hpt] at X
  exact X wi₁ wi₂

/-- The per-tilt crossing price produced by `same_data_rowG`. -/
def crossT {k l p:ℕ} (P:ProbabilityMeasure (Vec p)) (a β σ h:ℝ) (j:Fin p) {L:ℝ}
    (cap:∀y,|rowG a β σ h j y|≤L) (M ρ b s d:ℝ) (n:ℕ) (w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ) :ℝ:=
  let Q:=rowTilt P (rowG a β σ h j) (rowG_measurable a β σ h j) cap
  let ρ':=ρ+2*exp (2*L)*∫x,|rowG a β σ h j x| ∂(P:Measure (Vec p))
  48/43*(√3*√(π/((1-ρ'^2)/(8*b^2))))*
    (3*((∫x,w₁ x ∂sample Q k)+(∫y,w₂ y ∂sample Q l))+
      4*(|s|+d)*(6*exp (2*L)*(M+1)/n+2*(exp (2*L)*|a+β| *((M+1+2*(M+1))/2))^2))+
    2*(96/43*(ρ'^k+ρ'^l))

/-- **Two-half crossing of one observed column at Gaussian height, floor-free.**
`P(|col_j − s| ≤ W ≤ 1/s) ≤ e^{1−s²}(Z₊T₊ + Z₋T₋) + N(M/h⁴)C e^{−t²/2}/t`, `t = s − 3/s`,
where `Z_±` are the two diagonal-tilt mgfs and `T_±` the crossing prices under those tilts. -/
theorem two_half_cramer {k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p]
    (bal₁:k+l≤3*k) (bal₂:k+l≤3*l) (P:ProbabilityMeasure (Vec p)) {M κ K L τm Cm:ℝ}
    (data:dataClass P M κ K) (mills:ScalarIIDMills M τm Cm) (Cn:0≤Cm) (j:Fin p)
    {s h b ρ:ℝ} (s3:3≤s) (hh:0<h) (n4:4≤k+l)
    (range:2*((1+(s-3/s))^3/sqrt ((k+l:ℕ):ℝ))≤τm)
    (lev:∀σ:ℝ,(σ=1 ∨ σ=-1)→∀y:ℝ,
      |(s/sqrt ((k+l:ℕ):ℝ))*cut h y+σ*(s^2/((k+l:ℕ):ℝ))*(cut h y^2-1)|≤L)
    (hb:0<b)
    (hcr:∀t,b≤|t|→‖∫y,Complex.exp
        (↑(t*WildTangentStrip.tangentValue (s/(2*sqrt ((k+l:ℕ):ℝ))) (y j))*Complex.I)
        ∂(P:Measure (Vec p))‖ ≤ ρ)
    (hρ0 : 0 ≤ ρ)
    (hρ':∀σ:ℝ,(σ=1 ∨ σ=-1)→ρ+2*exp (2*L)*(∫x,|rowG (s/sqrt ((k+l:ℕ):ℝ)) (s^2/((k+l:ℕ):ℝ)) σ h j x|
        ∂(P:Measure (Vec p)))<1)
    (w₁:Rows k p→ℝ) (w₂:Rows l p→ℝ) (wm₁:Measurable w₁) (wm₂:Measurable w₂)
    (wn₁:∀x,0≤w₁ x) (wn₂:∀x,0≤w₂ x)
    (wi:∀σ:ℝ,∀hσ:(σ=1 ∨ σ=-1),
      Integrable w₁ (sample (rowTilt P (rowG (s/sqrt ((k+l:ℕ):ℝ)) (s^2/((k+l:ℕ):ℝ)) σ h j)
        (rowG_measurable _ _ _ _ j) (fun y=>lev σ hσ (y j))) k) ∧
      Integrable w₂ (sample (rowTilt P (rowG (s/sqrt ((k+l:ℕ):ℝ)) (s^2/((k+l:ℕ):ℝ)) σ h j)
        (rowG_measurable _ _ _ _ j) (fun y=>lev σ hσ (y j))) l)) :
    let N:=k+l
    let a:=s/sqrt (N:ℝ)
    let β:=s^2/(N:ℝ)
    let W:=fun x:Rows N p=>w₁ (WildTangentStrip.halves k l x).1+w₂ (WildTangentStrip.halves k l x).2
    let t:=s-3/s
    (sample P N).real {x| |column x j-s|≤W x ∧ W x≤1/s}≤
      exp (1-s^2)*(
        (∫x,exp (twoTilt a β 1 h j x) ∂sample P N)*
          crossT P a β 1 h j (fun y=>lev 1 (Or.inl rfl) (y j)) M ρ b s (1/s) N w₁ w₂+
        (∫x,exp (twoTilt a β (-1) h j x) ∂sample P N)*
          crossT P a β (-1) h j (fun y=>lev (-1) (Or.inr rfl) (y j)) M ρ b s (1/s) N w₁ w₂)+
      (N:ℝ)*(M/h^4)*(Cm*exp (-(t^2)/2)/t):=by
  intro N a β W t
  have sp:0<s:=by linarith
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k+l)))
  have mp:0<sqrt (N:ℝ):=sqrt_pos.mpr np
  have an:0≤a:=div_nonneg sp.le mp.le
  have bn:0≤β:=div_nonneg (sq_nonneg _) np.le
  have θp:0<a+β:=add_pos_of_pos_of_nonneg (div_pos sp mp) bn
  have hm₁:Measurable (fun x:Rows N p=>(WildTangentStrip.halves k l x).1):=measurable_pi_lambda _ (fun i=>measurable_pi_apply _)
  have hm₂:Measurable (fun x:Rows N p=>(WildTangentStrip.halves k l x).2):=measurable_pi_lambda _ (fun i=>measurable_pi_apply _)
  have wm:Measurable W:=(wm₁.comp hm₁).add (wm₂.comp hm₂)
  -- the tilted strip probabilities
  have tilt(σ:ℝ)(hσ:σ=1 ∨ σ=-1):((sample P N).tilted (twoTilt a β σ h j)).real
      {x| |column x j-s|≤W x ∧ W x≤1/s}≤crossT P a β σ h j (fun y=>lev σ hσ (y j)) M ρ b s (1/s) N w₁ w₂:=by
    have law:=sample_tilt_eq P (rowG a β σ h j) (rowG_measurable a β σ h j) (fun y=>lev σ hσ (y j)) N
    have e:(twoTilt (n:=N) a β σ h j)=fun x=>∑i,rowG a β σ h j (x i):=rfl
    rw [e,law]
    exact same_data_rowG (n:=N) rfl bal₁ bal₂ P data j hh.le an bn θp hσ (fun y=>lev σ hσ (y j))
      (by positivity) hb hcr hρ0 (hρ' σ hσ) w₁ w₂ wm₁ wm₂ wn₁ wn₂ (wi σ hσ).1 (wi σ hσ).2
  -- the good part
  have good:=strip_two_tilt P j (n:=N) (by linarith) hh (fun σ hσ y=>lev σ hσ y) W wm
  simp only at good
  -- the large part
  have s2nine:(3:ℝ)^2≤s^2:=pow_le_pow_left₀ (by norm_num) s3 2
  have st:t≤s:=by simp only [t];linarith only [show 0≤3/s by positivity]
  have tlo:s/2≤t:=by simp only [t];rw [le_sub_iff_add_le,←le_sub_iff_add_le'];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
  have t1:1≤t:=(show 1≤s/2 by linarith only [s3]).trans tlo
  let Large:Set (Rows N p):={x| (∃i,h < |x i j|) ∧ t^2+2≤(column x j)^2}
  have big:(sample P N).real Large≤(N:ℝ)*(M/h^4)*(Cm*exp (-(t^2)/2)/t):=
    WildTangentStrip.high_observation_debit P data mills Cn j hh n4 t1 range
  have meet:{x:Rows N p| |column x j-s|≤W x ∧ W x≤1/s}⊆
      ({x| |column x j-s|≤W x ∧ W x≤1/s}∩{x|∀i,|x i j|≤h})∪Large:=by
    intro x hx
    by_cases g:∀i,|x i j|≤h
    · exact Or.inl ⟨hx,g⟩
    · apply Or.inr;push_neg at g;refine ⟨g,?_⟩
      obtain ⟨cl,cap⟩:=hx
      have lo:s-1/s≤column x j:=by have q:=(abs_le.mp cl).1; simp only [W] at q cap ⊢; linarith
      have diff:0≤s-1/s:=by rw [sub_nonneg];apply (div_le_iff₀ sp).mpr;nlinarith only [s2nine]
      have a2:=pow_le_pow_left₀ diff lo 2
      have id:(s-1/s)^2-(t^2+2)=(2*s^2-8)/s^2:=by simp only [t];field_simp;ring
      have goodd:0≤(2*s^2-8)/s^2:=div_nonneg (by nlinarith only [s2nine]) (sq_nonneg _)
      exact (by linarith only [id,goodd]:t^2+2≤(s-1/s)^2).trans a2
  refine (measureReal_mono meet (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add ?_ big))
  refine good.trans ?_
  have z1:0≤∫x,exp (twoTilt a β 1 h j x) ∂sample P N:=integral_nonneg fun _=>(exp_pos _).le
  have z2:0≤∫x,exp (twoTilt a β (-1) h j x) ∂sample P N:=integral_nonneg fun _=>(exp_pos _).le
  have u1:=mul_le_mul_of_nonneg_left (tilt 1 (Or.inl rfl)) z1
  have u2:=mul_le_mul_of_nonneg_left (tilt (-1) (Or.inr rfl)) z2
  have:=add_le_add u1 u2
  exact mul_le_mul_of_nonneg_left this (exp_pos _).le

end Section813
end OrdinaryWildThreeHalves
