import ReservoirGroups
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
variable {I Ω:Type*}[Fintype I][MeasurableSpace Ω]

/-- Chernoff bound with the exact expected number of retained independent
rows. It permits the other mark probabilities to vanish identically. -/
theorem weight_count_bad_sum (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](S:I→Set Ω)(ms:∀i,MeasurableSet (S i))
    {L:ℝ}(el:L≤∑i,(μ i).real (S i)):
    (∑ m:I→Bool,if (countM m:ℝ)≤L/4 then (weight μ S m).toReal else 0)≤exp (-L/4):=by
  let t:=fun i=>(μ i).real (S i)
  have e2:exp (-1)≤1/2:=by rw [Real.exp_neg,inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)])
  have mgf:(∑m:I→Bool,(weight μ S m).toReal*exp (-(countM m:ℝ)))≤exp (-L/2):=by
    rw [count_mgf μ S ms]
    calc ∏i,(1-(1-exp (-1))*(μ i).real (S i)) ≤∏i,exp (-(t i)/2):=by
            apply prod_le_prod
            · intro i _
              rw [show 1-(1-exp (-1))*(μ i).real (S i)=(1-(μ i).real (S i))+exp (-1)*(μ i).real (S i) by ring]
              have b:(μ i).real (S i)≤1:=(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
              exact add_nonneg (sub_nonneg.mpr b) (mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg)
            · intro i _
              have l:=mul_le_mul_of_nonneg_right (show 1/2≤1-exp (-1) by linarith) (measureReal_nonneg (μ:=μ i) (s:=S i))
              linarith only [l,Real.add_one_le_exp (-(t i)/2)]
         _≤_:=by rw [←exp_sum,←sum_div,sum_neg_distrib];apply exp_le_exp.mpr;linarith only [el]
  have term (m:I→Bool):
      (if (countM m:ℝ)≤L/4 then (weight μ S m).toReal else 0)≤exp (L/4)*((weight μ S m).toReal*exp (-(countM m:ℝ))):=by
    split
    · rename_i h
      rw [mul_left_comm,←Real.exp_add];apply le_mul_of_one_le_right ENNReal.toReal_nonneg;exact one_le_exp_iff.mpr (by linarith)
    · positivity
  apply (sum_le_sum (s:=univ) (fun m _=>term m)).trans
  rw [←mul_sum];apply (mul_le_mul_of_nonneg_left mgf (exp_pos _).le).trans_eq
  rw [←Real.exp_add];congr 1;ring

def majorSet (a:I→Bool)(S:Set Ω)(i:I):Set Ω:=if a i then S else ∅
theorem major_meas (a:I→Bool){S:Set Ω}(m:MeasurableSet S)(i:I):MeasurableSet (majorSet a S i):=by unfold majorSet;split <;> simp_all
theorem active_count (a:I→Bool):Fintype.card (active a)=countM a:=by
  classical
  rw [Fintype.card_subtype];unfold countM; simp [Finset.sum_boole]

theorem majority_count (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)](P:Measure Ω)[IsProbabilityMeasure P]
    (a:I→Bool)(S:Set Ω)(m:MeasurableSet S){α:ℝ}(ap:0≤α)(mass:α≤P.real S)(onA:∀i,a i=true→μ i=P)
    (many:(Fintype.card I:ℝ)≤2*(countM a:ℝ)):
    (∑t:I→Bool,if (countM t:ℝ)≤α*(Fintype.card I)/8 then (weight μ (majorSet a S) t).toReal else 0)
    ≤exp (-(α*(Fintype.card I))/8):=by
  have eq:(∑i,(μ i).real (majorSet a S i))=(countM a:ℝ)*P.real S:=by
    unfold countM
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
    apply sum_congr rfl;intro i _;cases e:a i <;>simp [majorSet,e,onA]
  have en:α*(Fintype.card I)/2≤∑i,(μ i).real (majorSet a S i):=by
    rw [eq];nlinarith only [mul_le_mul_of_nonneg_left many ap,mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (countM a):0≤(countM a:ℝ))]
  have v:=weight_count_bad_sum μ (majorSet a S) (major_meas a m) en
  rw [show α*(Fintype.card I)/2/4=α*(Fintype.card I)/8 by ring,show -(α*(Fintype.card I)/2)/4= -(α*(Fintype.card I))/8 by ring] at v;exact v

theorem masked_only_major (μ:I→Measure Ω)[∀i,IsProbabilityMeasure (μ i)]
    (a t:I→Bool)(S:Set Ω)(h:weight μ (majorSet a S) t ≠ 0){i:I}(hit:t i=true):a i=true:=by
  cases q:a i
  · exfalso;apply h
    exact prod_eq_zero (mem_univ i) (by simp [majorSet,q,hit])
  · rfl

/-- Whichever of the original or reference types dominates the exact
leave-one-out hybrid supplies at least half of its indices. -/
theorem choose_majority (t:I→Bool):∃b:Bool,
    Fintype.card I≤2*countM (fun i=>decide (t i=b)):=by
  have eq:countM (fun i=>decide (t i=true))+countM (fun i=>decide (t i=false))=Fintype.card I:=by
    unfold countM;rw [←sum_add_distrib]
    calc (∑i:I,((if decide (t i=true) then 1 else 0)+(if decide (t i=false) then 1 else 0)))=∑_:I,1:=by
              apply sum_congr rfl;intro i _;cases t i <;>simp
         _=_:=by simp
  by_cases h:Fintype.card I≤2*countM (fun i=>decide (t i=true))
  · exact ⟨true,h⟩
  · exact ⟨false,by omega⟩
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.majority_count
#print axioms SelfNormalized.EmpiricalReservoir.choose_majority
