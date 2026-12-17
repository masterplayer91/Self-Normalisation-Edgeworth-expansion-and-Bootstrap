import SelfNormalized.Section827JoinJoint
import SelfNormalized.Section827JoinLoss
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

namespace Pop
variable {P:RowLaw p} {h:ℝ→Rows n p→ℝ} {W:Set (Rows n p)} {A J F:ℝ}

def moveCost (p:ℕ) (M L J A F:ℝ):ℝ:=
  L+(F*|1+p*M|+(4+J)*L)+((A^2+8*F)*|1+p*M|+16*L)

theorem Matches.estimate [NeZero n] (m:Matches P n η L J A F h W)
    (hm:momentBound P 6 M) (ep:0<η) (fp:0<F) (jp:0<J)
    (ha:a∈Icc η (1-η)):
    excess P n a≤moveCost p M L J A F/(n:ℝ)^2:=by
  have ap:=ep.trans_le ha.1
  have au:a<1:=by linarith [ha.2]
  obtain ⟨i,j⟩:=disp_int P ap au n
  obtain ⟨wi,we⟩:=sixthWidth_mean (n:=n) P M hm
  have u:=we.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have wn:=fun x:Rows n p=>(sixthWidth_pos x).le
  have sum:Integrable (fun x=>displacement a x-h a x) (sample P n):=i.sub (m.integrable a ha)
  have high:∀x,|displacement a x-h a x|≤4+J:=fun x=>(abs_sub ..).trans
    (add_le_add (disp_le ap au x) (m.bounded a ha x))
  have bound:=exceptional_integral sum.abs wi wn fp.le (show 0≤4+J by positivity) high
    (fun x hx=>(m.move a ha x hx).1) m.prob u
  have v:|expectedMove P n a-(∫x,h a x ∂sample P n)|≤
      F*(|1+p*M|/(n:ℝ)^2)+(4+J)*(L/(n:ℝ)^2):=by
    unfold expectedMove
    rw [←integral_sub i (m.integrable a ha)]
    exact abs_integral_le_integral_abs.trans bound
  have e:=m.center a ha
  rw [abs_sub_comm] at v
  have e':=(abs_sub_le (cdf P n a-a) (∫x,h a x ∂sample P n) (expectedMove P n a)).trans
    (add_le_add e v)
  have hq:∀x:Rows n p,displacement a x^2≤16:=by
    intro x
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (disp_le ap au x) 2).trans_eq (by norm_num)
  have sq:=exceptional_integral j wi wn (show 0≤A^2+8*F by positivity) (by norm_num: (0:ℝ)≤16)
    hq (fun x hx=>square_from_move (wn x) fp.le (disp_le ap au x) (m.move a ha x hx).2) m.prob u
  refine (add_le_add e' sq).trans_eq ?_
  unfold moveCost
  ring

/-- The actual combined conditional quantile removes the unshifted rank
bias in mean through order one over n, with a quadratic bound for its motion. -/
theorem mean_calibration (P:RowLaw p)
    (std:standardRows P) (hm:momentBound P 6 M)
    (sp:spectralBounds P κ U) (kp:0<κ) (up:0<U)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,∀[NeZero n],∀a∈Icc η (1-η),
      |cdf P n a-a-expectedMove P n a| + (∫x,displacement a x^2 ∂sample P n) ≤ C/(n:ℝ)^2:=by
  obtain ⟨L,J,A,F,lp,jp,ap,fp,all⟩:=joint_expansion P std hm sp kp up gap bp ru ep eu
  let G:=moveCost p M L J A F
  have gp:0<G:=by unfold G moveCost;positivity
  refine ⟨G+21*L,by positivity,?_⟩
  intro n inst a ha
  have nn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have np:0<(n:ℝ)^2:=by positivity
  rcases lt_or_ge L ((n:ℝ)^2) with large|small
  · obtain ⟨w,χ,d₀,Z,m⟩:=all n large
    exact (m.estimate hm ep fp jp ha).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) np.le)
  exact (excess_small P n (ep.trans_le ha.1) (by linarith [ha.2])).trans
    ((le_div_iff₀ np).mpr (by linarith only [gp,small]))

#print axioms mean_calibration
end Pop

end SelfNormalized.TwoRunBounds
end
