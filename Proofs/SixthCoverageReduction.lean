import SixthParentTransfer
open MeasureTheory Real Finset Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents

/-- Coverage estimates on truly bounded standardized row laws imply the
original sixth-moment assertion with denominator n² and without support
assumptions. Only the common population lift gap is used in this transfer. -/
theorem sixth_coverage_from_bounded (p s:ℕ)[NeZero p](j:Method){η M κ K b ρ:ℝ}
    (ep:0<η)(eh:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r1:ρ<1)
    (bounded:∀D U k L c r:ℝ,(0 < D) → (0 ≤ U) → (0 < k) → (0 < L) → (0 < c) → (0 ≤ r) → (r < 1) →
      ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](Q:RowLaw p),standardRows Q→momentBound Q 6 U→spectralBounds Q k L→
      liftGap Q s c r→(∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤D*sqrt n)→
      ∀a∈Icc η (1-η),|coverage Q (rule (n:=n) j η) a-a|≤C/(n:ℝ)^2):
    FixedEmpiricalRate p (fun _ _=>rule j η) 6 2 η M κ K b ρ s:=by
  obtain ⟨N,D,U,k,L,c,r,dp,Up,sp,Lp,cp,rr,parents⟩:=sixth_parent_transfer p s mp kp Kp bp r1
  have r0:0≤max 0 r:=le_max_left ..
  have rl:max 0 r<1:=max_lt zero_lt_one rr
  obtain ⟨H,Hp,R⟩:=bounded D U k L c (max 0 r) dp Up sp Lp cp r0 rl
  let C:=1+(N:ℝ)^2+H+2*(1+(p:ℝ)*M)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro n inst P std mom spec gap
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
  have n1:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  simp only [Real.rpow_two]
  unfold uniformError;apply csSup_le
  · exact (Set.nonempty_Icc.mpr (by linarith)).image _
  · rintro _ ⟨a,ha,rfl⟩
    by_cases large:N≤n
    · obtain ⟨Q,sQ,mQ,cQ,gQ,cap,coverageDiff⟩:=parents n large P std mom spec gap
      have g:liftGap Q s c (max 0 r):=fun t ht=>(gQ t ht).trans (le_max_right ..)
      have z:=R n Q sQ mQ cQ g cap a ha
      have d:=coverageDiff j ep eh ha
      have tr:=abs_add_le (coverage P (rule (n:=n) j η) a-coverage Q (rule (n:=n) j η) a) (coverage Q (rule (n:=n) j η) a-a)
      rw [sub_add_sub_cancel] at tr
      apply (tr.trans (add_le_add d z)).trans
      rw [←add_div];apply div_le_div_of_nonneg_right _ (sq_nonneg _);dsimp only [C];linarith only [sq_nonneg (N:ℝ)]
    · have av:0≤a ∧ a≤1:=⟨ep.le.trans ha.1,by linarith [ha.2]⟩
      have ev:0≤coverage P (rule (n:=n) j η) a ∧ coverage P (rule (n:=n) j η) a≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
      have one:|coverage P (rule (n:=n) j η) a-a|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
      apply one.trans
      rw [le_div_iff₀ (sq_pos_of_pos n1),one_mul]
      have nn:(n:ℝ)≤N:=by exact_mod_cast (le_of_lt (lt_of_not_ge large))
      dsimp only [C];nlinarith only [pow_le_pow_left₀ n1.le nn 2,Hp.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) mp]
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.sixth_coverage_from_bounded
