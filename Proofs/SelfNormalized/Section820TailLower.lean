import SelfNormalized.Section820TailFeature

/-! A joint Gram lower bound, simultaneous in both centering parameters.
The restrictions on the data and weights concern only the nonnegative
terms used to certify the lower bound. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 1600000
variable {n p:ℕ} {M κ K U B:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

def tailQuad (a d:ℝ) (m:Fin 3→Fin 3→ℝ) :=
  m 2 2 + a^2*m 0 2 + d^2*m 0 0 - 2*a*m 1 2 - 2*d*m 1 1 + 2*a*d*m 0 1

theorem tailQuad_min (a d:ℝ) (m:Fin 3→Fin 3→ℝ)
    (dev:∀r s,|m r s-tailTarget r*tailTarget s|≤1/8):
    (1+a^2+d^2)/2 ≤ tailQuad a d m := by
  have h22:=dev 2 2
  have h02:=dev 0 2
  have h00:=dev 0 0
  have h12:=dev 1 2
  have h11:=dev 1 1
  have h01:=dev 0 1
  norm_num [tailTarget,show (2:Fin 3)≠1 by decide] at h22 h02 h00 h12 h11 h01
  have mt : ∀u v e:ℝ, |e|≤1/8 → |2*u*v*e|≤(u^2+v^2)/8 := by
    intro u v e he
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0≤2* |u| * |v|)).trans ?_
    nlinarith only [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  have l₀ : 7/8≤m 0 0:=by linarith only [(abs_le.mp h00).1]
  have l₁ : 7/8≤m 0 2:=by linarith only [(abs_le.mp h02).1]
  unfold tailQuad
  linarith only [(abs_le.mp h22).1,mul_le_mul_of_nonneg_left l₀ (sq_nonneg d),
    mul_le_mul_of_nonneg_left l₁ (sq_nonneg a),(abs_le.mp (mt a 1 _ h12)).2,
    (abs_le.mp (mt d 1 _ h11)).2,(abs_le.mp (mt a d _ h01)).1,
    sq_nonneg a,sq_nonneg d]

theorem tailQuad_point (j:Fin p) (K a d:ℝ) (z:Vec p × ℝ) :
    tailQuad a d (fun r s=>tailFeature K j r s z) ≤
      if |z.1 j|≤K then (z.2*z.1 j-a*z.2-d)^2 else 0:=by
  by_cases x:|z.1 j|≤K
  · by_cases w:|z.2|≤K
    · norm_num [tailQuad,tailFeature,affineFeature,x,w]
      exact le_of_eq (by ring)
    · simp [tailQuad,tailFeature,affineFeature,x,w,sq_nonneg]
  · simp [tailQuad,tailFeature,affineFeature,x]

theorem tailQuad_sum [NeZero n] (j:Fin p) (K a d:ℝ) (z:Fin n→Vec p × ℝ) :
    (n:ℝ)*tailQuad a d (fun r s=>blockAverage univ (tailFeature K j r s) z)
      ≤ ∑i∈univ.filter (fun i=>|(z i).1 j|≤K), ((z i).2*(z i).1 j-a*(z i).2-d)^2 := by
  rw [sum_filter]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun i _=>tailQuad_point j K a d (z i))
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  simp only [tailQuad,blockAverage,sum_add_distrib,sum_sub_distrib,←mul_sum]
  exact le_of_eq (by field_simp)

theorem tailGram_off [NeZero n] (wt:weightClass ν B) (data:dataClass P M κ U)
    (ko:1≤K) (bk:B≤K) (loss:M/K^2≤1/16)
    (z:Fin n→Vec p × ℝ) (good:z∉tailBad P ν K n)
    (j:Fin p) (a d:ℝ):
    (1/2:ℝ)*n*(1+a^2+d^2) ≤
      ∑i∈univ.filter (fun i=>|(z i).1 j|≤K), ((z i).2*(z i).1 j-a*(z i).2-d)^2 := by
  let m:=fun r s=>blockAverage univ (tailFeature K j r s) z
  have dev (r s:Fin 3): |m r s-tailTarget r*tailTarget s|≤1/8:=by
    let u:=∫y,tailFeature K j r s y ∂(tailPair P ν:Measure (Vec p × ℝ))
    have d₁:|m r s-u| < 1/16:=lt_of_not_ge fun b=>good (mem_iUnion.mpr ⟨(j,r,s),b⟩)
    have d₂:|u-tailTarget r*tailTarget s| ≤ 1/16:=(tailFeature_bias wt data ko bk j r s).trans loss
    exact (abs_sub_le _ u _).trans (by linarith only [d₁,d₂])
  exact (show (1/2:ℝ)*n*(1+a^2+d^2)=(n:ℝ)*((1+a^2+d^2)/2) by ring).le.trans
    ((mul_le_mul_of_nonneg_left (tailQuad_min a d m dev) (Nat.cast_nonneg _)).trans
      (tailQuad_sum j K a d z))


end OrdinaryWildThreeHalves.EvenFit.One
end
