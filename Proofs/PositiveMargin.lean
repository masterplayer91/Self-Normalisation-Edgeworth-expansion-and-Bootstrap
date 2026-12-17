import MarginScales
import MarginOrder
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments Real Finset RowCoefficient RetainedJoin PopulationAssembly
open scoped BigOperators Matrix

/-- The log-free rectangle remainder at the displayed moment order q when the law
satisfies the strictly stronger marginal Q-moment bound. -/
def MarginRemainder (s:ℕ)(q Q M κ K b ρ:ℝ):Prop:=
  ∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P Q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ b ρ→∀B,isRectangle B→
    |rectangleMass P n B-expansion P A B s n|≤C*((wScale n p)^s+tailScale n p q)

private theorem liftOrder (s k:ℕ)(ss:2≤s)(sk:k=s ∨ k=s+1) {q r Q M κ K b ρ:ℝ}
    (qr:q<r)(rQ:r≤Q)(rl:(k:ℝ)+1≤r)(ru:r≤(k:ℝ)+2)
    (m0:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):MarginRemainder s q Q M κ K b ρ:=by
  let d:=r-((k:ℝ)+1)
  have d0:0≤d:=sub_nonneg.mpr rl
  have d1:d≤1:=by dsimp [d];linarith
  have er:(k:ℝ)+1+d=r:=by dsimp [d];ring
  have rpos:0≤r:=by linarith only [rl,(Nat.cast_nonneg k:0≤(k:ℝ))]
  have sk1:s≤k:=by rcases sk with h|h <;> omega
  obtain ⟨C,S,cp,sp,Z⟩:=PopulationTheorems.theorem_2_5 k (ss.trans sk1) d0 d1 (by linarith : 0≤1+M) kp Kp bp r0 r1
  simp only [er] at Z
  obtain ⟨G,G1,absorb⟩:=marginScales k rpos qr
  let H:=coarseH k κ (1+M)
  let D:=2*(1+(s-1:ℕ)*coarseH s κ (1+M))
  have h0:0≤H:=coarseH_nonneg _ _ (by linarith)
  have hj:0≤coarseH s κ (1+M):=coarseH_nonneg _ _ (by linarith)
  have D0:0≤D:=by unfold D;positivity
  let T:=1+D+C*(1+G)+H
  have cg:0≤C*G:=mul_nonneg cp.le (by linarith)
  have t0:0<T:=by dsimp [T];nlinarith only [D0,h0,cp,cg]
  refine ⟨T,S,t0,sp,?_⟩
  intro n p hn hp P A std mom spec fac gap B rect
  have mr:=marginalMomentLower P rpos rQ mom
  have wp:0≤wScale n p:=by rw [←CutProjection.population_cubic_identity hn hp];dsimp [CutProjection.paperX];positivity
  have ep:0<ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have tq:0≤tailScale n p q:=by unfold tailScale;positivity
  have ww:0≤(wScale n p)^s:=pow_nonneg wp _
  have rate:0≤(wScale n p)^s+tailScale n p q:=add_nonneg ww tq
  by_cases sw:wScale n p≤1
  · have ks:(wScale n p)^k≤(wScale n p)^s:=pow_le_pow_of_le_one wp sw sk1
    have h:=Z n p hn hp P A std mr spec fac gap B rect
    have er':|expansion P A B k n-expansion P A B s n|≤H*(wScale n p)^s:=by
      rcases sk with rfl|rfl
      · simp only [sub_self,abs_zero];exact mul_nonneg h0 ww
      · exact boundedOrderStep (by omega) hn hp P A B (by simpa using rl) (by linarith) kp Kp std mr spec fac rect
    have plus:|rectangleMass P n B-expansion P A B s n|≤
        C*((wScale n p)^s+G*tailScale n p q)+H*(wScale n p)^s:=
      (abs_sub_le _ (expansion P A B k n) _).trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left (add_le_add ks (absorb hn hp sw)) cp.le)) er')
    apply plus.trans
    calc _≤(C*(1+G)+H)*((wScale n p)^s+tailScale n p q):=by
          nlinarith only [mul_nonneg cg ww,mul_nonneg cp.le tq,mul_nonneg h0 tq]
         _≤_:=mul_le_mul_of_nonneg_right (by dsimp [T];linarith) rate
  · have ls:(s+1:ℕ)≤r:=by
      have a:(s:ℝ)≤k:=by exact_mod_cast sk1
      push_cast;linarith
    have co:=coarseLogfree hn hp P A B ls (by linarith) kp Kp std mr spec fac rect (le_of_not_ge sw)
    apply co.trans
    change D*(wScale n p)^s≤_
    calc _≤D*((wScale n p)^s+tailScale n p q):=by gcongr;linarith
         _≤_:=mul_le_mul_of_nonneg_right (by dsimp [T];nlinarith only [cp,cg,h0]) rate

/-- The positive-moment-margin corollary of Theorem 2.5 for every dimension and
sample size, including its integer endpoint. The result uses the order-(s+1)
projection constant at the endpoint. -/
theorem higher_order_margin (s:ℕ)(ss:2≤s){δ ε M κ K b ρ:ℝ}(dp:0<δ)(d1:δ≤1)(ep:0<ε)
    (m0:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    MarginRemainder s (s+1+δ) (s+1+δ+ε) M κ K b ρ:=by
  by_cases de:δ=1
  · subst δ
    apply liftOrder s (s+1) ss (Or.inr rfl) (r:=(s:ℝ)+2+min ε 1) (by linarith [lt_min ep (by norm_num : (0:ℝ)<1)])
      (by linarith [min_le_left ε 1]) (by push_cast;linarith [le_min ep.le (by norm_num : (0:ℝ)≤1)])
      (by push_cast;linarith [min_le_right ε 1]) m0 kp Kp bp r0 r1
  · have h:0<1-δ:=by linarith [lt_of_le_of_ne d1 de]
    apply liftOrder s s ss (Or.inl rfl) (r:=(s:ℝ)+1+δ+min ε (1-δ)) (by linarith [lt_min ep h])
      (by linarith [min_le_left ε (1-δ)]) (by linarith [le_min ep.le h.le])
      (by linarith [min_le_right ε (1-δ)]) m0 kp Kp bp r0 r1
end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.higher_order_margin
