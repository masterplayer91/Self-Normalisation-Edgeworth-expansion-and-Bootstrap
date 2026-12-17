import NormalizeBoundedParent
open MeasureTheory Real Finset Set Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents

/-- A bounded *standardized* parent for every sufficiently large n, with a
fixed covariance interval, a fixed Cramér cutoff/gap (any specified degree),
and all four actual coverages within 2(1+pM)/n² of the original. -/
theorem sixth_parent_transfer (p:ℕ)[NeZero p](s:ℕ){M κ K b ρ:ℝ}
    (mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(gap1:ρ<1):
    ∃N:ℕ,∃D U k L b' ρ':ℝ,0<D ∧ 0≤U ∧ 0<k ∧ 0<L ∧ 0<b' ∧ ρ'<1 ∧
    ∀n:ℕ,[NeZero n]→N≤n→∀P:RowLaw p,standardRows P→momentBound P 6 M→spectralBounds P κ K→liftGap P s b ρ→
    ∃Q:RowLaw p,standardRows Q ∧ momentBound Q 6 U ∧ spectralBounds Q k L ∧ liftGap Q s b' ρ' ∧
      (∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤D*sqrt n) ∧
      ∀(j:Method){η a:ℝ},0<η→η≤1/2→a∈Icc η (1-η)→
        |coverage P (rule (n:=n) j η) a-coverage Q (rule (n:=n) j η) a|≤2*(1+p*M)/(n:ℝ)^2:=by
  let B:=1+(p:ℝ)*M;let k0:=κ/2;let K0:=K+κ/2
  let d:ℝ:=(sqrt k0)⁻¹;let l:ℝ:=(sqrt K0)⁻¹
  have k0p:0<k0:=half_pos kp;have K0p:0<K0:=add_pos Kp (half_pos kp)
  have dp:0<d:=inv_pos.mpr (sqrt_pos.mpr k0p)
  have lp:0<l:=inv_pos.mpr (sqrt_pos.mpr K0p)
  have cpos:0<min 1 l:=lt_min zero_lt_one lp
  have Bp:0<B:=by dsimp only [B];positivity
  let bound:=max 1 (max B (max (6*p*B/κ) (8*B/(1-ρ))))
  obtain ⟨N,nB⟩:=exists_nat_ge bound
  refine ⟨N,d,d^6*(M+3*B),k0*l^2,K0*d^2,b/(min 1 l)^s,(1+ρ)/2,
    dp,by positivity,by positivity,by positivity,by positivity,by linarith,?_⟩
  intro n inst hn P std mom sP gP
  have nge:bound≤(n:ℝ):=nB.trans (by exact_mod_cast hn)
  have n1:1≤(n:ℝ):=(le_max_left ..).trans nge
  have np:0<(n:ℝ):=zero_lt_one.trans_le n1
  have n2:(n:ℝ)≤(n:ℝ)^2:=by nlinarith only [mul_le_mul_of_nonneg_right n1 np.le]
  have n3:(n:ℝ)≤(n:ℝ)^3:=n2.trans (by nlinarith only [mul_le_mul_of_nonneg_left n1 (sq_nonneg (n:ℝ))])
  have nbig:= (le_max_right ..).trans nge
  have bN:B≤n:=(le_max_left ..).trans nbig
  have nlast: max (6*p*B/κ) (8*B/(1-ρ))≤n := (le_max_right ..).trans nbig
  have cN:6*(p:ℝ)*B≤n*κ:=(div_le_iff₀ kp).mp ((le_max_left ..).trans nlast)
  have gN:8*B≤n*(1-ρ):=(div_le_iff₀ (sub_pos.mpr gap1)).mp ((le_max_right ..).trans nlast)
  have b2:B≤(n:ℝ)^(3:ℝ):=by exact (bN.trans n3).trans_eq (Real.rpow_natCast (n:ℝ) 3).symm
  obtain ⟨Q,mean,supp,mo,sp,g,cover⟩:=bounded_parent_at_sqrt (n:=n) P (q:=6) (by norm_num) std mom sP
    (by simpa only [show (6:ℝ)/2=3 by norm_num] using b2)
  have cost:(p:ℝ)*(3*B/(n:ℝ)^2)≤κ/2:=by
    rw [←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos np)]
    have cN2:=cN.trans (mul_le_mul_of_nonneg_right n2 kp.le)
    convert mul_le_mul_of_nonneg_left cN2 (show 0≤(1/2:ℝ) by norm_num) using 1 <;> ring
  have sQ:spectralBounds Q k0 K0:=by
    intro z;have a:=sp z
    simp only [show ((6:ℝ)-2)/2=2 by norm_num,Real.rpow_two] at a
    have zz:0≤∑i,z i^2:=sum_nonneg (fun i _=>sq_nonneg _)
    constructor
    · exact (mul_le_mul_of_nonneg_right (show k0≤κ-p*(3*B/(n:ℝ)^2) by dsimp only [k0];linarith only [cost]) zz).trans a.1
    · exact a.2.trans (mul_le_mul_of_nonneg_right (show K+p*(3*B/(n:ℝ)^2)≤K0 by dsimp only [K0];linarith only [cost]) zz)
  let dQ:=fun i=>(sqrt (correl Q i i))⁻¹
  obtain ⟨ranges,std2,mom2,spec2,cap,gap2⟩:=normalize_bounded_parent Q (q:=6) k0p K0p (by decide) (sqrt_nonneg _) mean supp mo sQ
  refine ⟨scaleLaw dQ Q,std2,mom2,spec2,gap2 s b ((1+ρ)/2) ?_,cap,?_⟩
  · intro v vbig
    have a:=g s b ρ gP v vbig
    apply a.trans
    change ρ+4*(B/(n:ℝ)^((6:ℝ)/2))≤(1+ρ)/2
    rw [show (6:ℝ)/2=(3:ℕ) by norm_num,Real.rpow_natCast]
    have big:=gN.trans (mul_le_mul_of_nonneg_right n3 (sub_nonneg.mpr gap1.le))
    have cr:4*B/(n:ℝ)^3≤(1-ρ)/2:=by
      rw [div_le_iff₀ (pow_pos np 3)]
      convert mul_le_mul_of_nonneg_left big (show 0≤(1/2:ℝ) by norm_num) using 1 <;> ring
    rw [←mul_div_assoc];linarith only [cr]
  · intro j η a ep el ha
    have pd(i):0<dQ i:=lp.trans_le (ranges i).1
    rw [positive_scale_coverage Q dQ pd j ep el ha]
    simpa only [show ((6:ℝ)-2)/2=2 by norm_num,Real.rpow_two] using cover j ep el ha

end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.sixth_parent_transfer
