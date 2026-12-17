import SelfNormalized.Section820OneCent
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem capped_entries [NeZero n][NeZero p] (x:Rows n p) (w:Vec n) (j:Fin p)
    {a d τ r:ℝ} (bn:0≤B) (cp:0<c) (tp:0<τ) (tu:τ≤1)
    (cap:16*(B^2+1)*entryConst B c*τ≤1)
    (rt:rate n p≤τ) (wb:∀i,|w i|≤B)
    (rp:0<r) (h:c*n*(1+a^2+d^2)≤r^2):
    let I:=cutoff x j τ
    let y:=fun i=>w i*x i j-a*w i-d
    let A:=trimmed I y r
    let D:=√(logSize n p)
    (∀i,8*(B^2+1)*D*|A i|≤1) ∧
      (2*D)^3*(∑i,|A i|^3) ≤ 32*entryConst B c^3*(1+spikePrice x j):=by
  intro I y A D
  let z:=D/√(n:ℝ)
  let L:=entryConst B c
  have dp:0<D:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p))
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ln:0≤L:=by unfold L entryConst;positivity
  have zn:0≤z:=by unfold z;positivity
  have zt:z≤τ:=(scaled_rate (n:=n) (p:=p)).2.trans rt
  have one (i:Fin n) (hi:i∈I):D*|A i| ≤ L*(z*|x i j| +z):=by
    dsimp only [A,trimmed]
    rw [if_pos hi]
    exact (mul_le_mul_of_nonneg_left (centred_bound bn cp np rp h (wb i)) dp.le).trans_eq
      (by unfold L z;ring)
  constructor
  · intro i
    by_cases hi:i∈I
    · have t:z*|x i j|≤τ:=(mem_filter.mp hi).2
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left ((one i hi).trans
        (mul_le_mul_of_nonneg_left (add_le_add t zt) ln)) (by positivity)).trans ?_
      unfold L;linarith only [cap]
    · simp [A,trimmed,hi]
  · let u:=fun i=>min (1:ℝ) ((z*|x i j|)^3)
    have h1(i:Fin n):(2*D)^3*|A i|^3≤32*L^3*(z^3+u i):=by
      by_cases hi:i∈I
      · have t:z*|x i j|≤τ:=(mem_filter.mp hi).2
        have lo:0≤z*|x i j|:=by positivity
        have eq:u i=(z*|x i j|)^3:=min_eq_right (pow_le_one₀ lo (t.trans tu))
        rw [eq,←mul_pow,mul_assoc]
        refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (one i hi) (by norm_num:(0:ℝ)≤2)) 3).trans ?_
        have g:0≤L^3*(z*|x i j|+z)*(z*|x i j|-z)^2:=by positivity
        linarith only [g]
      · have ui:0≤u i:=by unfold u;positivity
        simp only [A,trimmed,if_neg hi,abs_zero,zero_pow (by decide:3≠0),mul_zero]
        positivity
    rw [mul_sum]
    refine (sum_le_sum (fun i _=>h1 i)).trans ?_
    rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have zz:(n:ℝ)*z^3≤1:=(scaled_rate (n:=n) (p:=p)).1.le.trans (rt.trans tu)
    exact mul_le_mul_of_nonneg_left (add_le_add zz le_rfl) (by positivity)

end OrdinaryWildThreeHalves.EvenFit.One
