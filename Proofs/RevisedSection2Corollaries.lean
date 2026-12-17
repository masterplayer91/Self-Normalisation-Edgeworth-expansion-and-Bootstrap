import PaperVerified
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments Real Finset
open scoped BigOperators Matrix

/-- Fixed dimension at the endpoint moment, retaining the logarithmic factor. -/
theorem corollary_2_6 (s p:ℕ)(ss:2≤s)(hp:0<p){δ M κ K b ρ:ℝ}
    (dp:0<δ)(d1:δ≤1)(m0:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃ C:ℝ,0<C ∧ ∀n:ℕ,0<n→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P (s+1+δ) M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P p b ρ→∀B,isRectangle B→
    |rectangleMass P n B-expansion P A B s n|≤C/(n:ℝ)^(((s:ℝ)-1+δ)/2)* (1+(((s:ℝ)-1+δ)/2)*log n)^((s:ℝ)+1+δ+1):=by
  obtain ⟨C,S,cp,sp,h⟩:=(theorem_2_5 s ss dp d1 m0 kp Kp bp r0 r1).1
  have lp:0<ell p:=by unfold ell;linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  let W:=(ell p^(3/2:ℝ))^s
  let B0:=(ell p)^(((s:ℝ)+1+δ)/2)
  have wpos:0<W:=pow_pos (rpow_pos_of_pos lp _) _
  have bpos:0<B0:=rpow_pos_of_pos lp _
  refine ⟨C*(W+B0),by positivity,?_⟩
  intro n hn P A std mom spec fac gap B rect
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have g:projectedGap P ⌈S*(1+log n)⌉₊ b ρ:=fun J ne _=>gap J ne (by simpa using Finset.card_le_univ J)
  have hd:(n:ℝ)^(((s:ℝ)-1+δ)/2)≤(sqrt n)^s:=by
    rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul np.le]
    apply rpow_le_rpow_of_exponent_le n1;linarith
  have ub:(wScale n p)^s≤W/(n:ℝ)^(((s:ℝ)-1+δ)/2):=by
    dsimp [wScale,W];rw [div_pow];gcongr
  have w:=h n p hn hp P A std mom spec fac g B rect
  apply w.trans
  have bt:tailScale n p (s+1+δ)=B0/(n:ℝ)^(((s:ℝ)-1+δ)/2):=by unfold tailScale B0;congr 3;ring
  let a:ℝ:=((s:ℝ)-1+δ)/2
  let q:ℝ:=(s:ℝ)+1+δ
  have sn:(2:ℝ)≤s:=by exact_mod_cast ss
  have a0:0≤a:=by dsimp [a];linarith
  have q0:0≤q:=by dsimp [q];linarith
  have e1:1≤ell p:=by unfold ell;linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have b1:1≤B0:=one_le_rpow e1 (by linarith)
  have ww:0≤(wScale n p)^s:=by unfold wScale;positivity
  have lo:((n:ℝ)^a)⁻¹ ≤ tailScale n p q+(wScale n p)^s:=by
    rw [bt,←one_div];exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right b1 (rpow_nonneg np.le _)) ww
  have hlog:=log_le_log (inv_pos.mpr (lt_of_lt_of_le (inv_pos.mpr (rpow_pos_of_pos np a)) lo))
    (inv_anti₀ (inv_pos.mpr (rpow_pos_of_pos np a)) lo)
  rw [inv_inv,log_rpow np] at hlog
  have apos:0≤a*log n:=mul_nonneg a0 (log_nonneg n1)
  have dc:cutoffScale s n p q≤1+a*log n:=add_le_add_left (max_le apos hlog) _
  have d0:0≤cutoffScale s n p q:=by unfold cutoffScale;positivity
  let L:=(1+a*log n)^(q+1)
  have L1:1≤L:=one_le_rpow (by linarith) (by linarith)
  have dL:(cutoffScale s n p q)^(q+1)≤L:=rpow_le_rpow d0 dc (by linarith)
  change C*((wScale n p)^s+tailScale n p q*(cutoffScale s n p q)^(q+1))≤C*(W+B0)/(n:ℝ)^a*L
  rw [bt]
  have uw:(wScale n p)^s≤W/(n:ℝ)^a*L:=ub.trans (le_mul_of_one_le_right (by positivity) L1)
  calc _ ≤ C*(W/(n:ℝ)^a*L+B0/(n:ℝ)^a*L):=by
          apply mul_le_mul_of_nonneg_left _ cp.le
          exact add_le_add uw (mul_le_mul_of_nonneg_left dL (by positivity))
       _ = _ := by ring

theorem corollary_2_2 {q M b ρ:ℝ} (hq:3<q)(lq:q≤4)(m0:0≤M)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1) : TwoTermProductRate q M b ρ :=
  (theorem_2_1 hq lq m0 (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) bp r0 r1).2.1
end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.corollary_2_2
#print axioms SelfNormalized.Manuscript.corollary_2_6
