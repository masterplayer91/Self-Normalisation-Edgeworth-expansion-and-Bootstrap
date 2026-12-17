import Theorem43SingleEven
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

/-- Scaling is used to mark columns in the proof. It does not appear
in either fitted statistic. -/
def amplify (K:ℝ) (x:Rows n p):Rows n p:=fun i j=>K*x i j

namespace Drop
variable {lo mid hi h a b K : ℝ} {v:Vec n}

theorem retained_mean [NeZero n] (ok:¬omitted v lo mid hi h) (hu:h≤1) (cap:hi^2/(n:ℝ)≤1):
    |(∑i,v i)/n|^2 ≤ lo^2+3:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have each(i:Fin n):v i^2/(n:ℝ) ≤ lo^2/n + middle n lo mid (v i) + hit mid (v i):=by
    have hu: |v i| ≤ hi:=retained_observation_bound v ok i
    have a:= (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu 2) np.le).trans cap
    rw [sq_abs] at a
    by_cases t:mid< |v i|
    · rw [hit,if_pos t];exact a.trans (le_add_of_nonneg_left (by
        unfold middle;split_ifs<;>positivity))
    rw [hit,if_neg t,add_zero]
    unfold middle
    by_cases l:lo< |v i|
    · rw [if_pos ⟨l,le_of_not_gt t⟩];exact le_add_of_nonneg_left (by positivity)
    · have sq:=pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt l) 2
      rw [sq_abs] at sq
      rw [if_neg (fun h=>l h.1),add_zero]
      exact div_le_div_of_nonneg_right sq np.le
  have sum:=sum_le_sum (s:=univ) (fun i _=>each i)
  have q:(n:ℝ)*(lo^2/n)=lo^2:=by field_simp
  rw [←sum_div,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,q] at sum
  have r:(∑i,middle n lo mid (v i))≤h:=le_of_not_gt fun e=>ok (Or.inr (Or.inr e))
  have l:(∑i,hit mid (v i))<2:=lt_of_not_ge fun e=>ok (Or.inr (Or.inl e))
  rw [sq_abs,div_pow]
  refine (div_le_div_of_nonneg_right (sum_sq v) (sq_nonneg _)).trans ?_
  rw [show n*(∑i,v i^2)/(n:ℝ)^2=(∑i,v i^2)/(n:ℝ) by field_simp;ring]
  linarith only [r,l,sum,hu]

theorem retained_shift {w:Vec n} (ok:¬omitted v lo mid hi h) (hn:0≤h)
    {L T H:ℝ} (ln:0≤lo) (lt:lo≤L) (mt:mid≤T) (ht:hi≤H)
    (lm:L≤T) (lh:L≤H) (cap:T^2/(n:ℝ)≤h/4)
    (bound:∀i,L< |w i|→2*|w i|≤|v i|) :
    ¬omitted w L T H h:=by
  have hit_le (c d:ℝ) (cd:c≤d) (ld:L≤d) (i:Fin n):hit d (w i)≤hit c (v i):=by
    unfold hit
    split_ifs with q r
    · exact le_rfl
    · linarith only [q,r,cd,bound i (ld.trans_lt q),abs_nonneg (w i)]
    all_goals norm_num
  have charge(i:Fin n):middle n L T (w i)≤middle n lo mid (v i)/4+hit mid (v i)*(h/4):=by
    have z:0≤middle n lo mid (v i):=by unfold middle;split_ifs<;>positivity
    have nt:0≤hit mid (v i):=by unfold hit;split_ifs<;>norm_num
    unfold middle
    split_ifs with e
    · have u:=pow_le_pow_left₀ (show 0≤2*|w i| by positivity) (bound i e.1) 2
      rw [mul_pow,sq_abs,sq_abs] at u
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg nt (by positivity)))
      have b:=div_le_div_of_nonneg_right u (Nat.cast_nonneg n)
      rw [mul_div_assoc] at b;linarith only [b]
    · have u:mid< |v i|:=by
        apply lt_of_not_ge;intro j
        apply ‹¬(lo< |v i| ∧ |v i|≤mid)›; exact ⟨by linarith only [lt,e.1,bound i e.1,ln],j⟩
      have q:=pow_le_pow_left₀ (abs_nonneg _) e.2 2
      rw [sq_abs] at q
      rw [hit,if_pos u,one_mul,zero_div,zero_add]
      exact (div_le_div_of_nonneg_right q (Nat.cast_nonneg _)).trans cap
    all_goals positivity
  rintro (a|a|a)
  · exact ok (Or.inl (a.trans (sum_le_sum (fun i _=>hit_le hi H ht lh i))))
  · exact ok (Or.inr (Or.inl (a.trans (sum_le_sum (fun i _=>hit_le mid T mt lm i)))))
  · have r:(∑i,middle n lo mid (v i))≤h:=le_of_not_gt fun e=>ok (Or.inr (Or.inr e))
    have l:(∑i,hit mid (v i))<2:=lt_of_not_ge fun e=>ok (Or.inr (Or.inl e))
    have s:=sum_le_sum (s:=univ) (fun i _=>charge i)
    rw [sum_add_distrib,←sum_div,←sum_mul] at s
    linarith only [a,s,r,mul_le_mul_of_nonneg_right l.le hn,hn]
end Drop

end OrdinaryWildThreeHalves.EvenFit.One
