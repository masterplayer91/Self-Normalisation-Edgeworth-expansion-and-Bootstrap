import SelfNormalized.Section839IntPopDiscard
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

namespace Strip
open Base
variable {L r:ℝ} {Y:Vec p→ℝ}
variable [NeZero n] [NeZero p]

/-- Include large entries at low or negative cutoffs. The direct union
bound is used only when centrality already bounds the dimension. -/
theorem entry_trim (h:Response.Central P F M κ K η (Response.height η p) s)
    (mn:0≤M) (small:logSize n p^3/n≤1) (rp:0<r) :
    (Base.sample P n).real (large_entry n p r s) ≤
      M/r^4*tailBudget M K η * (logSize n p^3/n) := by
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos _)
  have rn:0≤logSize n p^3/n:=by positivity
  rcases le_total 3 s with high|low
  · refine (debit h.law (margin_small high) rp).trans ?_
    rw [tail_rate P rp s]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (tailSum_bound h mn small) (by positivity)) rn
  let D:=logSize n p
  let T:=r*√n/√D
  have tp:0<T:=by unfold T D; positivity
  let E:=fun j:Fin p=>{x:Rows n p|∃i,T^4<(x i j)^4}
  have sub:large_entry n p r s ⊆ ⋃j,E j:=by
    rintro x ⟨j,_,i,hx⟩
    refine Set.mem_iUnion.mpr ⟨j,i,?_⟩
    have q:=pow_lt_pow_left₀ hx tp.le (show (4:ℕ)≠0 by decide)
    rw [←abs_pow,abs_of_nonneg (show 0≤x i j^4 by positivity)] at q
    exact q
  have one(j:Fin p):(Base.sample P n).real (E j)≤n*M/T^4:=
    large_row P n ((measurable_pi_apply j).pow_const 4) (h.law.1 j).2.2.1
      (fun _=>by positivity) (h.law.1 j).2.2.2 (by positivity)
  have e:=(measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans (sum_le_sum (s:=univ) (fun j _=>one j)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have b:(p:ℝ)≤tailBudget M K η:=by
    unfold tailBudget
    linarith only [h.low_count low,le_abs_self (Response.lowCount K η),abs_nonneg (tailCost M K η)]
  have pd:(p:ℝ)/D≤tailBudget M K η:=by
    exact (div_le_self (Nat.cast_nonneg _) (logSize_ge_one n p)).trans b
  refine e.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pd (show 0≤M/r^4 by positivity)) rn))
  unfold T D
  rw [div_pow,mul_pow,show (√n)^4=(n:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt np.le],
      show (√(logSize n p))^4=logSize n p^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt dp.le]]
  field_simp
  <;> ring

open Classical in
def retained (Y:Vec p→ℝ) (g r s:ℝ) (x:Rows n p) :=
  univ.filter fun j=>s<component x j+g*empirical Y x ∧
    ∀i, Y (x i)^2 ≤ r^2*(n:ℝ)^2/(logSize n p)^3 ∧ |x i j|≤r*√n/√(logSize n p)

theorem retained_meas (ym:Measurable Y) (g r s:ℝ) (J:Finset (Fin p)):
    MeasurableSet ((retained (n:=n) Y g r s) ⁻¹' {J}) := by
  let X:=retained (n:=n) Y g r s
  have em:Measurable (empirical (n:=n) Y):=by unfold empirical;fun_prop
  have m(j:Fin p):MeasurableSet {x:Rows n p|j∈X x}:=by
    simp only [X,retained,mem_filter,mem_univ,true_and,Set.setOf_and,Set.setOf_forall]
    apply MeasurableSet.inter
    · apply measurableSet_lt measurable_const
      unfold component columnNorm
      fun_prop
    apply MeasurableSet.iInter;intro i
    exact (measurableSet_le (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) measurable_const)
  have eq:X ⁻¹' {J} = ⋂ j:Fin p, {x:Rows n p| j∈X x ↔ j∈J}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq,Finset.ext_iff]
  change MeasurableSet (X ⁻¹' {J})
  rw [eq]
  apply MeasurableSet.iInter;intro j
  by_cases jn:j∈J
  · simpa only [jn,iff_true] using m j
  · simpa only [jn,iff_false] using (m j).compl

#print axioms entry_trim
#print axioms retained_meas
end Strip
end OrdinaryWildThreeHalves.Calibration.Endpoints
