import SelfNormalized.Section820OneSquare
import SelfNormalized.Section820OneCap
import SelfNormalized.Section820TailRows
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811 RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- A tail estimate uniform in the two actual centering constants. Large
entries are deleted only in this proof; the event on the left is the full,
twice recomputed bootstrap score for the original untrimmed column. -/
theorem spike_tail {K c d:ℝ} (wt:weightClass ν B) (kp:0<K) (cp:0<c) (dn:0≤d) :
    ∃δ C:ℝ,0<δ ∧ 0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],rate n p≤δ→
      ∀(x:Rows n p)(w:Vec n)(j:Fin p),(∀i,|w i|≤B)→
      (∀a t:ℝ,c*n*(1+a^2+t^2) ≤ ∑i∈univ.filter (fun i=>|x i j|≤K),
        (w i*x i j-a*w i-t)^2)→∀s:ℝ,√((lowerEnvelope p d)^2+2)≤s→
      (p:ℝ)*(sample ν n).real {v|s≤column (resample (resample x w) v) j} ≤
        C*logSize n p*exp (C*spikePrice x j):=by
  obtain ⟨u,hu⟩:=wt.2.2.exists
  have bn:0≤B:=(abs_nonneg _).trans hu
  let L:=entryConst B c
  have lp:0<L:=by unfold L entryConst;positivity
  have cc:0≤cubicCost B:=by unfold cubicCost;positivity
  let τ:=min 1 (1/(16*(B^2+1)*L))
  have tp:0<τ:=by unfold τ;positivity
  have tu:τ≤1:=min_le_left ..
  have cap:16*(B^2+1)*L*τ≤1:=by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let F:=1/τ^3+cubicCost B*(32*L^3)
  have fn:0≤F:=by unfold F;positivity
  obtain ⟨C,Cp,mills⟩:=mills_spike dn fn
  refine ⟨min τ (τ/K),C,by positivity,Cp,?_⟩
  intro n p _ _ hδ x w j wb gram s hs
  let q:=lowerEnvelope p d
  let D:=√(logSize n p)
  let S:=spikePrice x j
  let I:=cutoff x j τ
  let a:=(∑i,x i j)/n
  let t:=(∑i,resample x w i j)/n
  let y:=fun i=>w i*x i j-a*w i-t
  let r:=√(∑i∈I,y i^2)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<D:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p))
  have tk:rate n p *K≤τ:=(le_div_iff₀ kp).mp (hδ.trans (min_le_right ..))
  have h0:c*n*(1+a^2+t^2)≤∑i∈I,y i^2:=spike_gram x w j kp (gram a t) tk
  have rp:0<r:=sqrt_pos.mpr (lt_of_lt_of_le (by positivity) h0)
  have eq:r^2=∑i∈I,y i^2:=Real.sq_sqrt (sum_nonneg fun _ _=>by positivity)
  have h1:=capped_entries x w j (a:=a) (d:=t) bn cp tp tu cap (hδ.trans (min_le_left ..)) wb rp
    (h0.trans_eq eq.symm)
  have z:=tail_square wt bn y I rp eq dp (mills n p).1 h1.1
  have sub:{v|s≤column (resample (resample x w) v) j}⊆
      {v|q^2+2≤(partialSN univ (fun i=>v i*y i))^2}:=by
    intro v hv
    have e:=pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs.trans hv) 2
    rw [Real.sq_sqrt (by positivity),spike_rows x w v j] at e
    exact e
  have sn:0≤S:=by unfold S spikePrice;exact sum_nonneg fun _ _=>by positivity
  refine le_trans (mul_le_mul_of_nonneg_left ((measureReal_mono sub).trans z) (Nat.cast_nonneg _))
    (le_trans ?_ ((mills n p).2 S sn))
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by norm_num)) (Nat.cast_nonneg p)
  have card:(Iᶜ.card:ℝ)≤1/τ^3*(1+S):=by
    refine (cutoff_size x j tp tu).trans ?_
    rw [show 1/τ^3*(1+S)=(1+S)/τ^3 by ring]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [mul_assoc (cubicCost B)]
  refine (add_le_add (add_le_add (le_refl (-(q^2/2))) card)
    (mul_le_mul_of_nonneg_left h1.2 cc)).trans_eq ?_
  unfold F L S q
  ring
#print axioms spike_tail

end OrdinaryWildThreeHalves.EvenFit.One
