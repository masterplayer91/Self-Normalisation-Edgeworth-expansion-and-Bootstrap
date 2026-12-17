import EndpointClass
open MeasureTheory Set Real
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents

/-- At cutoff √n, the support reduction has precisely the target n power,
for each of the four finite-table decisions. The same bounded law serves
all central levels, all trial rules, and all the lifted frequency inequalities. -/
theorem bounded_parent_at_sqrt {p n:ℕ} [NeZero p] [NeZero n] (P:RowLaw p) {q M κ K:ℝ}
    (hq:2≤q)(std:standardRows P)(mom:momentBound P q M)(sp:spectralBounds P κ K)
    (budget:1+(p:ℝ)*M≤(n:ℝ)^(q/2)) :
    let B:=1+(p:ℝ)*M
    let r:=(n:ℝ)^((q-2)/2)
    ∃Q:RowLaw p,
      (∫x:Vec p,x ∂(Q:Measure (Vec p)))=0 ∧ (∀ᵐ x ∂(Q:Measure (Vec p)),‖x‖≤Real.sqrt n) ∧
      momentBound Q q (M+3*B) ∧ spectralBounds Q (κ-p*(3*B/r)) (K+p*(3*B/r)) ∧
      (∀d b ρ,liftGap P d b ρ → liftGap Q d b (ρ+4*(B/(n:ℝ)^(q/2)))) ∧
      (∀j:Method,∀{η a:ℝ},0<η → η≤1/2 → a∈Icc η (1-η) →
        |coverage P (rule (n:=n) j η) a-coverage Q (rule (n:=n) j η) a|≤2*B/r) := by
  intro B r
  have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have sq(x:ℝ):(Real.sqrt (n:ℝ))^x=(n:ℝ)^(x/2):=by rw [Real.sqrt_eq_rpow,←Real.rpow_mul np.le];congr 1;ring
  have d : (Real.sqrt (n:ℝ))^(2-q)=r⁻¹:=by
    rw [sq,show (2-q)/2= -((q-2)/2) by ring,Real.rpow_neg np.le]
  obtain ⟨Q,mean,supp,ms,ss,gap,cover⟩:=truncated_class P hq std mom sp (Real.sqrt_pos.mpr np) (by rw [sq];exact budget)
  have inv:(n:ℝ)^(q/2)=(n:ℝ)*r :=by
    dsimp only [r]
    calc _=(n:ℝ)^(1+((q-2)/2)):=by congr 1;ring
         _=_:=by rw [Real.rpow_add np,Real.rpow_one]
  refine ⟨Q,mean,supp,ms,?_,?_,?_⟩
  · simpa only [d,div_eq_mul_inv,B] using ss
  · simpa only [sq,B] using gap
  · intro j η a ep eh ha
    have h:=cover n j ep eh ha
    rw [sq,inv] at h
    apply h.trans_eq
    change 2*(n:ℝ)*(B/((n:ℝ)*r))=2*B/r
    have rp:0<r:=Real.rpow_pos_of_pos np _
    field_simp <;> ring

/-- After charging the cut, a bounded-row result valid for the modified
spectral, moment, and lift constants gives the original rate without losing
a logarithm or a power. This is a transfer lemma; the bounded-row probability
estimate is its explicit hypothesis. -/
theorem restore_bounded_coverage {p n:ℕ} [NeZero p] [NeZero n] (P:RowLaw p) {q M κ K η:ℝ}
    (hq:2≤q)(std:standardRows P)(mom:momentBound P q M)(sp:spectralBounds P κ K)
    (budget:1+(p:ℝ)*M≤(n:ℝ)^(q/2))(ep:0<η)(half:η≤1/2)(j:Method)(C:ℝ)
    (restricted:let B:=1+(p:ℝ)*M;let r:=(n:ℝ)^((q-2)/2)
      ∀Q:RowLaw p,(∫x:Vec p,x ∂(Q:Measure (Vec p)))=0 →
      (∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤Real.sqrt n) → momentBound Q q (M+3*B) →
      spectralBounds Q (κ-p*(3*B/r)) (K+p*(3*B/r)) →
      (∀d b ρ,liftGap P d b ρ → liftGap Q d b (ρ+4*(B/(n:ℝ)^(q/2)))) →
      ∀a∈Icc η (1-η),|coverage Q (rule (n:=n) j η) a-a|≤C/r) :
    uniformError P (rule (n:=n) j η) η≤(C+2*(1+(p:ℝ)*M))/(n:ℝ)^((q-2)/2) := by
  obtain ⟨Q,mean,supp,ms,ss,gap,cost⟩:=bounded_parent_at_sqrt (n:=n) P hq std mom sp budget
  unfold uniformError
  apply csSup_le
  · exact (Set.nonempty_Icc.mpr (by linarith)).image _
  · rintro _ ⟨a,ha,rfl⟩
    have h:=restricted Q mean supp ms ss gap a ha
    have c:=cost j ep half ha
    have t:=abs_add_le (coverage P (rule (n:=n) j η) a-coverage Q (rule (n:=n) j η) a)
      (coverage Q (rule (n:=n) j η) a-a)
    rw [sub_add_sub_cancel] at t
    rw [add_div];linarith only [t,h,c]
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.restore_bounded_coverage
