import PositiveMargin
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments Real Finset
open scoped BigOperators Matrix

/-- At any fixed p, a positive moment margin gives the classical fractional
power of n, without a logarithmic multiplier. -/
theorem higher_order_margin_fixed (s p:ℕ)(ss:2≤s)(hp:0<p){δ ε M κ K b ρ:ℝ}
    (dp:0<δ)(d1:δ≤1)(ep:0<ε)(m0:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃ C:ℝ,0<C ∧ ∀n:ℕ,0<n→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P (s+1+δ+ε) M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P p b ρ→∀B,isRectangle B→
    |rectangleMass P n B-expansion P A B s n|≤C/(n:ℝ)^(((s:ℝ)-1+δ)/2):=by
  obtain ⟨C,S,cp,sp,h⟩:=higher_order_margin s ss dp d1 ep m0 kp Kp bp r0 r1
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
  rw [bt]
  calc _≤C*(W/(n:ℝ)^(((s:ℝ)-1+δ)/2)+B0/(n:ℝ)^(((s:ℝ)-1+δ)/2)):=by gcongr
       _=_:=by ring
end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.higher_order_margin_fixed
