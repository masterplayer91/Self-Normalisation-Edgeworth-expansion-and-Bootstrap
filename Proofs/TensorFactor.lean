import HermiteFactor

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.GrowingGaussian
open GaussianSymbols (wick)

def weightedCoefficient (I : Set ℝ) (r : ℝ) (j : ℕ) :=
    |∫x in I, wick j x ∂normal| * taylorWeight j r

private theorem weighted_nonneg (I : Set ℝ) {r : ℝ} (hr : 0≤r) (j : ℕ) :
    0≤weightedCoefficient I r j := by
  unfold weightedCoefficient taylorWeight; positivity

private theorem weighted_partial (I : Set ℝ) (r : ℝ) (m : ℕ) :
    ∑ j : Fin (m+1), weightedCoefficient I r j=localSeries m I r := by
  rw [Fin.sum_univ_eq_sum_range]; induction m with
  | zero =>
    simp [weightedCoefficient,taylorWeight,localSeries,wick,setIntegral_const,measureReal_nonneg]
  | succ k ih => rw [Finset.sum_range_succ,ih]; rfl

/-- All absolute homogeneous Taylor masses, summed up to arbitrary order in
each coordinate, with no power of the dimension outside the logarithm.
The left side uses the Gaussian Hermite integral of the actual events. -/
theorem tensor_hermite_factor {p : ℕ} (hp : 0<p) (m : ℕ)
    (I : Fin p→Set ℝ) (hI : ∀i,MeasurableSet (I i)) :
    let L := 1+log p
    (∑ v : Fin p→Fin (m+1), ∏ i,weightedCoefficient (I i) (safeRadius L) (v i)) ≤
      sqrt (∏i,normal.real (I i))*exp 4 := by
  intro L
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have pp1 : (1:ℝ)≤p := by exact_mod_cast hp
  have hL : 1≤L := by dsimp [L]; linarith [log_nonneg pp1]
  have norm_nonneg (i:Fin p) : 0≤localSeries m (I i) (safeRadius L) := by
    rw [←weighted_partial]; apply Finset.sum_nonneg; intro v _
    apply weighted_nonneg; unfold safeRadius; positivity
  have pointed (i:Fin p) : localSeries m (I i) (safeRadius L) ≤ sqrt (normal.real (I i))*exp (4*exp (-4*L)) := by
    apply (gaussian_hermite_factor hL m (hI i)).trans
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (4*exp (-4*L))]) (sqrt_nonneg _)
  have prod := Finset.prod_le_prod (s:=Finset.univ) (fun i _=>norm_nonneg i) (fun i _=>pointed i)
  rw [←Fintype.prod_sum (fun i (j:Fin (m+1))=>weightedCoefficient (I i) (safeRadius L) j)]
  simp_rw [weighted_partial]
  rw [Finset.prod_mul_distrib] at prod
  have roots (s : Finset (Fin p)) : (∏i∈s,sqrt (normal.real (I i)))=sqrt (∏i∈s,normal.real (I i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [Finset.prod_insert hi,ih]; exact (sqrt_mul ENNReal.toReal_nonneg _).symm
  rw [roots Finset.univ] at prod
  apply prod.trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←exp_nat_mul]
  apply exp_le_exp.mpr
  have e : exp (-4*L) ≤ (p:ℝ)⁻¹ := by
    calc exp (-4*L) ≤ exp (-(log p)) := exp_le_exp.mpr (by dsimp [L]; linarith [log_nonneg pp1])
         _ = _ := by rw [exp_neg,exp_log pp]
  have e' := mul_le_mul_of_nonneg_left e pp.le
  rw [mul_inv_cancel₀ pp.ne'] at e'
  linarith

/-- Restricting to total degree m is free in the same budget. -/
theorem homogeneous_hermite_factor {p : ℕ} (hp : 0<p) (m : ℕ) (I : Fin p→Set ℝ) (hI : ∀i,MeasurableSet (I i)) :
    let L := 1+log p
    (∑ v : Fin p→Fin (m+1) with (∑ i,((v i):ℕ))=m, ∏ i,weightedCoefficient (I i) (safeRadius L) (v i)) ≤
      sqrt (∏i,normal.real (I i))*exp 4 := by
  intro L
  apply le_trans _ (tensor_hermite_factor hp m I hI)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro v _ _
  apply Finset.prod_nonneg; intro i _
  apply weighted_nonneg
  have pp : (1:ℝ)≤p := by exact_mod_cast hp
  unfold safeRadius; positivity

end SelfNormalized.GrowingGaussian
