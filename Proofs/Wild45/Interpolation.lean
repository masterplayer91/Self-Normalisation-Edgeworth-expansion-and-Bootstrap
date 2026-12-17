import Wild45.OneStep
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset
abbrev joint (ν : ProbabilityMeasure ℝ) := (ν:Measure ℝ).prod N01
def test (a : Fin n → ℝ) (b : ℝ) (I : Finset (Fin n)) (z : Fin n → ℝ × ℝ) :=
  Φ (b + ∑ j,a j * if j ∈ I then (z j).1 else (z j).2)
theorem test_m (a : Fin n → ℝ) (b : ℝ) (I : Finset (Fin n)) :
    Measurable (test a b I) := by
  apply phi_cont.measurable.comp
  apply Measurable.const_add
  apply Finset.measurable_sum
  intro i _
  by_cases h : i ∈ I <;> simp only [h,↓reduceIte] <;> fun_prop

theorem test_update (a : Fin n → ℝ) (b : ℝ) (I : Finset (Fin n)) (i : Fin n)
    (z : Fin n → ℝ × ℝ) (w : ℝ × ℝ) :
    test a b I (setAt i z w) =
      Φ ((b + ∑ j ∈ univ.erase i, a j * if j ∈ I then (z j).1 else (z j).2) +
        a i * if i ∈ I then w.1 else w.2) := by
  unfold test
  rw [←sum_erase_add _ _ (mem_univ i), ←add_assoc]
  have eq : (∑ j ∈ univ.erase i, a j * if j ∈ I then (setAt i z w j).1 else (setAt i z w j).2) =
      ∑ j ∈ univ.erase i, a j * if j ∈ I then (z j).1 else (z j).2 := by
    apply sum_congr rfl;intro j hj
    simp only [setAt,(mem_erase.mp hj).1,↓reduceIte]
  rw [eq];simp [setAt]

def mixI (ν : ProbabilityMeasure ℝ) (a : Fin n → ℝ) (b : ℝ) (I : Finset (Fin n)) :=
  ∫ z, test a b I z ∂iid (joint ν) n

theorem test_step (m : Weight ν) (a : Fin n → ℝ) (b : ℝ) {I : Finset (Fin n)}
    (i : Fin n) (hi : i ∉ I) :
    |mixI ν a b (insert i I) - mixI ν a b I| ≤ factor ν * |a i|^3 := by
  let μ := joint ν
  letI : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  letI : IsProbabilityMeasure (iid μ n) := Measure.pi.instIsProbabilityMeasure _
  have it (S : Finset (Fin n)) : Integrable (test a b S) (iid μ n) :=
    (integrable_const (1:ℝ)).mono' (test_m a b S).aestronglyMeasurable
      (ae_of_all _ fun z => by unfold test; rw [Real.norm_of_nonneg (phi01 _).1];exact (phi01 _).2)
  have iu (S : Finset (Fin n)) : Integrable (fun z => ∫ w, test a b S (setAt i z w) ∂μ)
      (iid μ n) :=
    (((setAt_mp μ i).integrable_comp (test_m a b S).aestronglyMeasurable).mpr (it S)).integral_prod_left
  unfold mixI
  rw [refresh μ i _ (test_m a b (insert i I)) (it _), refresh μ i _ (test_m a b I) (it _)]
  apply bound_int (iu _) (iu _)
  intro z
  let t := b + ∑ j ∈ univ.erase i, a j * if j ∈ I then (z j).1 else (z j).2
  have eq : (∑ j ∈ univ.erase i, a j * if j ∈ insert i I then (z j).1 else (z j).2) =
      ∑ j ∈ univ.erase i, a j * if j ∈ I then (z j).1 else (z j).2 := by
    apply sum_congr rfl;intro j hj
    simp only [mem_insert,(mem_erase.mp hj).1,false_or]
  simp only [test_update,eq,mem_insert_self,hi,if_true,if_false]
  rw [integral_fun_fst (f:=fun w => Φ (t+a i*w)), integral_fun_snd (f:=fun z => Φ (t+a i*z))]
  simpa using replace1 m t (a i)

theorem test_sum (m : Weight ν) (a : Fin n → ℝ) (b : ℝ) (I : Finset (Fin n)) :
    |mixI ν a b I - mixI ν a b ∅| ≤ factor ν * ∑ i ∈ I, |a i|^3 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,mul_add]
    exact (abs_sub_le _ (mixI ν a b I) _).trans (add_le_add (test_step m a b i hi) ih)

def dot (a w : Fin n → ℝ) := ∑ i, a i * w i

theorem test_compare (m : Weight ν) (a : Fin n → ℝ) (b : ℝ) :
    |(∫ w, Φ (b + dot a w) ∂sample ν n) -
      (∫ w, Φ (b + dot a w) ∂gaussianColumn n)| ≤ factor ν * ∑ i, |a i|^3 := by
  let f := fun w => Φ (b + dot a w)
  have fm : Measurable f := phi_cont.measurable.comp (by unfold dot;fun_prop)
  have r := test_sum m a b univ
  have p := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => (ν:Measure ℝ)) (fun _ => N01)
  have a1 : mixI ν a b univ = ∫ w, f w ∂sample ν n := by
    have h := p.integral_comp' (fun z => f z.1)
    rw [integral_fun_fst,measureReal_univ_eq_one,one_smul] at h
    unfold mixI test
    simp only [mem_univ,if_true]
    exact h
  have a2 : mixI ν a b ∅ = ∫ w, f w ∂gaussianColumn n := by
    have h := p.integral_comp' (fun z => f z.2)
    rw [integral_fun_snd,measureReal_univ_eq_one,one_smul] at h
    unfold mixI test
    simp only [Finset.not_mem_empty,if_false]
    exact h
  rw [a1,a2] at r
  exact r

end Wild45
