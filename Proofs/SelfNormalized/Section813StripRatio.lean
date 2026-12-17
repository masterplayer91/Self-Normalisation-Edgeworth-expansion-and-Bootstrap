/-
  §8.13.1 crossing at rate D²/n: the strip likelihood ratio with two diagonal tilts.
  On the strip `|col − s| ≤ W ≤ 1/s` with no truncation, one of the two tilts
  `F_± = Σ a·cut + ±β(cut² − 1)` (`a = s/√n`, `β = s²/n`) is at least `s² − 1`. This removes the
  scatter event `{q ≤ 1 − 1/s²}` of Debraj's `relative_strip_at_cut`, the source of its `1/√n` floor.
-/
import SelfNormalized.Section813CramerCrossing

noncomputable section

open MeasureTheory Real ProbabilityTheory

namespace OrdinaryWildThreeHalves
namespace Section813

/-- The combined tilt with sign `σ`. -/
def twoTilt {n p:ℕ} (a β σ h:ℝ) (j:Fin p) (x:Rows n p):ℝ:=
  ∑i,(a*cut h (x i j)+σ*β*(cut h (x i j)^2-1))

theorem twoTilt_measurable {n p:ℕ} (a β σ h:ℝ) (j:Fin p) :
    Measurable (twoTilt (n:=n) a β σ h j):=by
  unfold twoTilt
  exact Finset.measurable_sum _ fun i _=>
    (measurable_const.mul ((cut_measurable h).comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))).add
      (measurable_const.mul ((((cut_measurable h).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))).pow_const 2).sub_const 1))

/-- On the untruncated strip one of the two tilts exceeds `s² − 1`. -/
theorem twoTilt_lower {n p:ℕ} [NeZero n] (x:Rows n p) (j:Fin p) {s h w:ℝ} (s2:2≤s)
    (close:|column x j-s|≤w) (wc:w≤1/s) (good:∀i,|x i j|≤h) :
    s^2-1≤twoTilt (s/sqrt n) (s^2/n) 1 h j x ∨ s^2-1≤twoTilt (s/sqrt n) (s^2/n) (-1) h j x:=by
  have sp:0<s:=by linarith
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have mp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have ms:(sqrt (n:ℝ))^2=n:=sq_sqrt np.le
  set Y:=∑i,x i j
  set V:=∑i,(x i j)^2
  have vn:0≤V:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have e(i):cut h (x i j)=x i j:=if_pos (good i)
  have low:s-1/s≤column x j:=by linarith only [(abs_le.mp close).1,wc]
  have s1:1/s<s:=by rw [div_lt_iff₀ sp];nlinarith
  have vp:0<V:=by
    rcases eq_or_lt_of_le vn with h0|h0
    · exfalso
      have c0:column x j=0:=by
        change Y/sqrt V=0;rw [← h0];simp
      linarith
    · exact h0
  set q:=V/n
  have qp:0<q:=div_pos vp np
  set r:=sqrt q
  have rp:0<r:=sqrt_pos.mpr qp
  have r2:r^2=q:=sq_sqrt qp.le
  have colr:(s/sqrt n)*Y=s*column x j*r:=by
    change (s/sqrt n)*Y=s*(Y/sqrt V)*sqrt (V/n)
    rw [Real.sqrt_div vn]; field_simp [(sqrt_pos.mpr vp).ne',mp.ne']
  have quad:(s^2/n)*(V-n)=s^2*(q-1):=by
    change _=s^2*(V/n-1);field_simp
  have form(σ:ℝ):twoTilt (s/sqrt n) (s^2/n) σ h j x=s*column x j*r+σ*(s^2*(q-1)):=by
    unfold twoTilt;simp_rw [e]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [colr,← quad];ring
  have sc:s^2-1≤s*column x j:=by
    have z:=mul_le_mul_of_nonneg_left low sp.le
    have eq:s*(s-1/s)=s^2-1:=by field_simp;ring
    linarith
  have s21:0≤s^2-1:=by nlinarith
  rcases le_or_lt 1 q with hq|hq
  · left;rw [form]
    have r1:1≤r:=by rw [show (1:ℝ)=sqrt 1 by simp];exact Real.sqrt_le_sqrt hq
    have:=mul_le_mul sc r1 zero_le_one (by nlinarith)
    nlinarith
  · right;rw [form]
    have rq:q≤r:=by nlinarith
    have a1:=mul_le_mul_of_nonneg_right sc rp.le
    have a2:(s^2-1)*(1-q)≤s^2*(1-q):=by nlinarith
    nlinarith

/-- **Strip likelihood ratio with two tilts.** -/
theorem strip_two_tilt {n p:ℕ} [NeZero n] (P:ProbabilityMeasure (Vec p)) (j:Fin p) {s h L:ℝ}
    (s2:2≤s) (hp:0<h)
    (lev:∀σ:ℝ,(σ=1 ∨ σ=-1)→∀y:ℝ,|(s/sqrt n)*cut h y+σ*(s^2/n)*(cut h y^2-1)|≤L)
    (W:Rows n p→ℝ) (wm:Measurable W) :
    let B:Set (Rows n p):={x| |column x j-s|≤W x ∧ W x≤1/s}
    let G:Set (Rows n p):={x|∀i,|x i j|≤h}
    let F:=fun σ:ℝ=>twoTilt (n:=n) (s/sqrt n) (s^2/n) σ h j
    (sample P n).real (B∩G)≤exp (1-s^2)*(
      (∫x,exp (F 1 x) ∂sample P n)*((sample P n).tilted (F 1)).real B+
      (∫x,exp (F (-1) x) ∂sample P n)*((sample P n).tilted (F (-1))).real B):=by
  intro B G F
  have cm:Measurable (fun x:Rows n p=>column x j):=by unfold column;fun_prop
  have bm:MeasurableSet B:=(measurableSet_le (cm.sub_const s).abs wm).inter (measurableSet_le wm measurable_const)
  have gmeas:MeasurableSet G:=by
    rw [show G=⋂i:Fin n,{x:Rows n p| |x i j|≤h} by ext x;simp [G]]
    exact MeasurableSet.iInter fun i=>measurableSet_le (((measurable_pi_apply j).comp (measurable_pi_apply i)).abs) measurable_const
  have one(σ:ℝ)(hσ:σ=1 ∨ σ=-1):(sample P n).real (B∩G∩{x|s^2-1≤F σ x})≤
      exp (1-s^2)*((∫x,exp (F σ x) ∂sample P n)*((sample P n).tilted (F σ)).real B):=by
    have Fm:Measurable (F σ):=twoTilt_measurable _ _ _ _ _
    have em:MeasurableSet (B∩G∩{x|s^2-1≤F σ x}):=(bm.inter gmeas).inter (measurableSet_le measurable_const Fm)
    have gi:Integrable (fun x=>exp (F σ x)) (sample P n):=int_bdd _ Fm.exp (V:=exp (∑_:Fin n,L)) (fun x=>by
      rw [abs_of_pos (exp_pos _)];apply exp_le_exp.mpr
      exact (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>lev σ hσ _)))
    have pr:=tilted_event_pricing (sample P n) (F σ) (s^2-1) _ em gi (fun x hx=>hx.2)
    have zn:0≤∫x,exp (F σ x) ∂sample P n:=integral_nonneg fun _=>(exp_pos _).le
    have mono:((sample P n).tilted (F σ)).real (B∩G∩{x|s^2-1≤F σ x})≤((sample P n).tilted (F σ)).real B:=
      measureReal_mono (fun x hx=>hx.1.1) (measure_ne_top _ _)
    refine pr.trans ?_
    rw [show exp (1-s^2)=exp (-(s^2-1)) by ring_nf]
    have:=mul_le_mul_of_nonneg_left mono (mul_nonneg zn (exp_pos (-(s^2-1))).le)
    linarith
  have cover:B∩G⊆(B∩G∩{x|s^2-1≤F 1 x})∪(B∩G∩{x|s^2-1≤F (-1) x}):=by
    rintro x ⟨⟨cl,wc⟩,good⟩
    rcases twoTilt_lower x j s2 cl wc good with h1|h1
    · exact Or.inl ⟨⟨⟨cl,wc⟩,good⟩,h1⟩
    · exact Or.inr ⟨⟨⟨cl,wc⟩,good⟩,h1⟩
  refine (measureReal_mono cover (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  have:=add_le_add (one 1 (Or.inl rfl)) (one (-1) (Or.inr rfl))
  linarith

end Section813
end OrdinaryWildThreeHalves
