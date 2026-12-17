import SelfNormalized.Section840ChooseScale
import SelfNormalized.Section840ChooseConstants
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
/-- Sufficient scalar checks for every tilt in the inversion, independent
of the data and of the choice of the projected coordinates. -/
structure Limits (n p k:ℕ) (s Y κ K H T B c L M ρ:ℝ) : Prop where
  hn:0≤H
  tn:0≤T
  bn:0≤B
  bh:1≤B*H^4
  bt:1≤B*T^2
  pos:1≤K
  cutoff:|s|≤K*√(logSize n p)
  energy:k*contourSize k κ Y≤(K*√(logSize n p))^2
  ceiling:K*√(logSize n p)*guardHeight n H T s (logSize n p)≤c
  mgf:tax n (K*√(logSize n p)) B c (Motion.price k L M)≤1/n
  tv:variation c (2*(K*√(logSize n p))/√n) B * Motion.price k L M ≤ (1-ρ)/8

theorem small_price (k:ℕ) (ln:0≤L) (mn:0≤M) :
    Motion.price k L M ≤ (L+2+2*M)*((k:ℝ)+1)^2 := by
  have i:1≤((k:ℝ)+1)^2:=one_le_pow₀ (by simp)
  have j:(k:ℝ)^2≤((k:ℝ)+1)^2:=by gcongr; simp
  unfold Motion.price
  nlinarith only [mul_le_mul_of_nonneg_left i (show 0≤L+2 by linarith),
    mul_le_mul_of_nonneg_left j mn]

theorem small_cost (k:ℕ) :
    cost ((k:ℝ)/32) ≤ cost 0 * exp (((k:ℝ)+1)/16) := by
  have i:1≤exp (((k:ℝ)+1)/16):=Real.one_le_exp (by positivity)
  have j:exp ((k:ℝ)/32) ≤ exp (((k:ℝ)+1)/16):=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  unfold cost tangentTaylorConstant
  rw [Real.exp_zero]
  have g:=le_mul_of_one_le_right
    (show 0≤exp 1+4+(4+exp 1)*exp 1+5 by positivity) i
  linarith only [g,j]

/-- A single scaled cubic control pays both prices, for every n. -/
theorem small_both [NeZero n] {v z R Q:ℝ}
    (vn:0≤v) (bn:0≤B) (rn:0≤R) (v1:v≤1)
    (vz:v≤z) (v3:v^3≤z/n) (bz:B≤z/n)
    (cq:cost c≤Q) (small:260*Q*z*R≤(1-ρ)/8) (nn:0≤ρ) :
    (fee c v B 4*R+fee c v B 3*R)≤1/n ∧ variation c v B*R ≤ (1-ρ)/8 := by
  have zn:=vn.trans vz
  have n1:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have np:0<(n:ℝ):=by positivity
  have v4:v^4≤z/n:=by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) v1).trans v3
  have qn:= (cost_nn _).trans cq
  have bd:∀i:ℕ, v^i≤z/n → fee c v B i*R ≤ Q*(64*(z/n)+z/n)*R:=by
    intro i vi
    unfold fee
    gcongr
  constructor
  · calc
      _ ≤ Q*(64*(z/n)+z/n)*R+Q*(64*(z/n)+z/n)*R:=add_le_add (bd 4 v4) (bd 3 v3)
      _ = (130*Q*z*R)/n := by ring
      _ ≤ 1/n := by
        apply div_le_div_of_nonneg_right _ np.le
        linarith only [small,nn]
  · have qt:1+exp c≤Q:=by linarith only [(cost_big c).2.2.1,cq]
    have q1:1≤Q:=by linarith only [(cost_big c).1,cq]
    have bm:B≤Q*z:=bz.trans ((div_le_self zn n1).trans (le_mul_of_one_le_left zn q1))
    unfold variation
    calc
      _ ≤ (2*Q*z*64+Q*z)*R := by gcongr
      _ = 129*Q*z*R := by ring
      _ ≤ 260*Q*z*R := by gcongr; norm_num
      _ ≤ _ := small
/-- Simultaneously satisfy the exponential-moment and variation requirements
of Limits at the actual growing order. Constants are independent of n,p,k. -/
theorem limits_last {A E L M ρ:ℝ} (a1:1≤A) (e1:1≤E) (ln:0≤L)
    (mn:0≤M) (rn:0≤ρ) (ru:ρ<1) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (n p k:ℕ) [NeZero n] [NeZero p],
      1≤k → k≤truncOrder (rate n p) → rate n p ≤ δ →
      let K:=(k:ℝ)*A
      let B:=E*rate n p^2/n
      let c:=(k:ℝ)/32
      tax n (K*√(logSize n p)) B c (Motion.price k L M)≤1/n ∧
      variation c (2*(K*√(logSize n p))/√n) B * Motion.price k L M ≤ (1-ρ)/8 := by
  have ap:0<A:=by linarith
  have ep:0<E:=by linarith
  have c0:0<cost 0:=by linarith only [(cost_big 0).1]
  let F:=(2*A)^3+E
  let H:=L+2+2*M
  let J:=(1-ρ)/8
  have fp:0<F:=by unfold F; positivity
  have hp:0<H:=by unfold H; positivity
  have jp:0<J:=by unfold J; linarith
  obtain ⟨δ₁,d1,s1⟩:=order_small fp 3
  obtain ⟨δ₂,d2,s2⟩:=order_small
    (show 0<260*cost 0*F*H/J by positivity) 5
  refine ⟨min 1 (min δ₁ δ₂),by positivity,?_⟩
  intro n p k _ _ kl ku sr
  have rp:=positive_rate n p
  obtain ⟨r1,r2⟩:=le_min_iff.mp sr
  obtain ⟨r3,r4⟩:=le_min_iff.mp r2
  have z1:=s1 n p k kl ku r3
  have z2:=s2 n p k kl ku r4
  let x:ℝ:=k+1
  let y:=exp (x/16)
  let z:=F*x^3*rate n p
  have xp:0<x:=by unfold x; positivity
  have y1:1≤y:=Real.one_le_exp (by positivity)
  have yp:0<y:=lt_of_lt_of_le zero_lt_one y1
  have zn:0≤z:=by unfold z; positivity
  have small:z≤1:=by
    calc
      _ ≤ z*y:=le_mul_of_one_le_right zn y1
      _ = F*x^3*y*rate n p:=by unfold z; ring
      _ ≤ 1:=z1
  have pc:Motion.price k L M≤H*x^2:=small_price k ln mn
  have q:260*(cost 0*y)*z*Motion.price k L M≤J:=by
    calc
      _ ≤ 260*(cost 0*y)*z*(H*x^2):=mul_le_mul_of_nonneg_left pc (by positivity)
      _ = (260*cost 0*F*H/J*x^5*y*rate n p)*J:=by unfold z; field_simp; ring
      _ ≤ J:=mul_le_of_le_one_left jp.le z2
  obtain ⟨vz,v3,bz⟩:=small_scale (n:=n) (p:=p) k a1 e1 r1
  have v1:=vz.trans small
  have pn:0≤Motion.price k L M:=by unfold Motion.price; positivity
  exact small_both (by positivity) (by positivity) pn v1 vz v3 bz (small_cost k) q rn
end OrdinaryWildThreeHalves.EvenFit.Signed
