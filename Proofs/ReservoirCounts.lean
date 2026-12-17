import ReservoirMasks
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
variable {I E:Type*}[Fintype I][MeasurableSpace E]
def countM (m:I→Bool):ℕ:=∑i,if m i then 1 else 0

theorem count_mgf (μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)](S:I→Set E)(ms:∀i,MeasurableSet (S i)):
    (∑m:I→Bool,(weight μ S m).toReal*exp (-(countM m:ℝ)))=
      ∏i,(1-(1-exp (-1))*(μ i).real (S i)):=by
  let f:=fun i (b:Bool)=>if b then (μ i).real (S i)*exp (-1) else (μ i).real (S i)ᶜ
  have term (m:I→Bool):(weight μ S m).toReal*exp (-(countM m:ℝ))=∏i,f i (m i):=by
    simp only [countM,weight,ENNReal.toReal_prod,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      ←sum_neg_distrib,Real.exp_sum,←prod_mul_distrib]
    apply prod_congr rfl;intro i _
    cases e:m i <;>simp [f,measureReal_def]
  simp_rw [term];rw [←Fintype.prod_sum]
  apply prod_congr rfl;intro i _
  rw [Fintype.sum_bool]
  simp only [f,Bool.true_eq_false,ite_true,if_false,Bool.false_eq_true]
  rw [measureReal_compl (ms i)];simp;ring

theorem weight_count_bad (μ:I→Measure E)[∀i,IsProbabilityMeasure (μ i)](S:I→Set E)(ms:∀i,MeasurableSet (S i))
    {α:ℝ}(lower:∀i,α≤(μ i).real (S i)):
    ∑ m:I→Bool, (if (countM m:ℝ)≤α*(Fintype.card I)/4 then (weight μ S m).toReal else 0)
      ≤exp (-(α*(Fintype.card I))/4):=by
  let N:ℝ:=Fintype.card I
  have e2:exp (-1)≤1/2:=by rw [Real.exp_neg,inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)])
  have mgf:(∑m:I→Bool,(weight μ S m).toReal*exp (-(countM m:ℝ)))≤exp (-(α*N)/2):=by
    rw [count_mgf μ S ms]
    calc ∏i, (1-(1-exp (-1))*(μ i).real (S i)) ≤∏_i:I,exp (-α/2):=by
            apply prod_le_prod
            · intro i _
              rw [show 1-(1-exp (-1))*(μ i).real (S i)=(1-(μ i).real (S i))+exp (-1)*(μ i).real (S i) by ring]
              have b: (μ i).real (S i)≤1:=(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
              exact add_nonneg (sub_nonneg.mpr b) (mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg)
            · intro i _
              have l:=mul_le_mul_of_nonneg_right (show 1/2≤1-exp (-1) by linarith) (measureReal_nonneg (μ:=μ i) (s:=S i))
              linarith only [l,lower i,Real.add_one_le_exp (-α/2)]
         _=_:=by rw [prod_const,card_univ,←Real.exp_nat_mul];dsimp [N];congr 1;ring
  have term (m:I→Bool):
      (if (countM m:ℝ)≤α*N/4 then (weight μ S m).toReal else 0)≤exp (α*N/4)*((weight μ S m).toReal*exp (-(countM m:ℝ))):=by
    split
    · rename_i h
      rw [mul_left_comm,←Real.exp_add];apply le_mul_of_one_le_right ENNReal.toReal_nonneg;exact one_le_exp_iff.mpr (by linarith)
    · positivity
  apply (sum_le_sum (s:=univ) (fun m _=>term m)).trans
  rw [←mul_sum];apply (mul_le_mul_of_nonneg_left mgf (exp_pos _).le).trans_eq
  rw [←Real.exp_add];congr 1;ring

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.weight_count_bad
