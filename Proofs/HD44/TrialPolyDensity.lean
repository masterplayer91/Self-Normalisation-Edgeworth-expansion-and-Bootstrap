import HD44.TrialPolyBlocks
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff Matrix
open Winner (dot freq V spatial)
open Set in
section
open Set
private theorem spatial_nonneg {k:ℕ} (x y:V k) : 0≤spatial x y :=
  Finset.prod_nonneg (fun _ _=>gaussianPDFReal_nonneg _ _ _)
private theorem integrable_spatial {k:ℕ} (x:V k) : Integrable (spatial x) := by
  exact Integrable.fintype_prod (fun i=>integrable_gaussianPDFReal (x i) 1)

theorem spatial_formula {k:ℕ} (x y:V k) : spatial x y =
    (Real.sqrt (2*Real.pi))⁻¹^k*Real.exp (-dot (x-y) (x-y)/2) := by
  unfold spatial dot
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum,Pi.sub_apply]
  congr 2
  rw [←Finset.sum_neg_distrib,Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring

private theorem box_formula {k:ℕ} (x:V k) (A:Fin k→Set ℝ) (hA:∀j,MeasurableSet (A j)) :
    (∫ y in univ.pi A,spatial x y) = ∏ j, (gaussianReal (x j) 1).real (A j) := by
  rw [←integral_indicator (MeasurableSet.univ_pi hA)]
  have e (y:V k) : (univ.pi A).indicator (spatial x) y =
      ∏ j,(A j).indicator (gaussianPDFReal (x j) 1) (y j) := by
    classical
    by_cases hy:y∈univ.pi A
    · rw [indicator_of_mem hy];unfold spatial;apply Finset.prod_congr rfl;intro j _
      rw [indicator_of_mem (hy j (mem_univ _))]
    · rw [indicator_of_not_mem hy]
      have bad:∃ j, y j∉A j := by simpa [Set.mem_univ_pi] using hy
      obtain ⟨i,hi⟩:=bad
      symm;exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl;intro j hj
  rw [integral_indicator (hA j),measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num),
      ENNReal.toReal_ofReal (integral_nonneg (fun z=>gaussianPDFReal_nonneg _ _ _))]

/-- Exact Lebesgue density of the smoothing law for each observed vector. -/
theorem actual_noise_density {k:ℕ} (x:V k) :
    (volume :Measure (V k)).withDensity (fun y=>ENNReal.ofReal (spatial x y)) =
      Measure.pi (fun j=>gaussianReal (x j) 1) := by
  symm;apply Measure.pi_eq
  intro A hA
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ←ofReal_integral_eq_lintegral_ofReal (integrable_spatial x).integrableOn
      (ae_of_all _ (spatial_nonneg x)),box_formula x A hA]
  simp only [measureReal_def]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
  apply Finset.prod_congr rfl;intro i _
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)


end

def feature (a : Coord n) (z : Vec n) := z a.1 * z a.2

theorem envelope (n : ℕ) : Laplace.Envelope (freq n) feature (fun z => dot z z) := by
  refine ⟨fun i => (measurable_pi_apply i.1).mul (measurable_pi_apply i.2),
    Tilt.dot_pos,?_,Tilt.prod_int n⟩
  intro i z
  have sq (j) : z j ^ 2 ≤ dot z z := by
    rw [pow_two]
    exact single_le_sum (f := fun k => z k * z k) (fun _ _ => mul_self_nonneg _) (mem_univ j)
  exact Tilt.mul_le_energy (sq _) (sq _)

def energy (B : Matrix (Fin n) (Fin n) ℝ) : Arr n := fun a =>
  ((if a.1=a.2 then 1 else 0) - ∑ i, B i a.1 * B i a.2)/2

def pot (S : Set (Vec n)) (t : Arr n) :=
  Laplace.transform (freq n) feature (S.indicator 1) t

theorem pot_smooth {S : Set (Vec n)} (hs : MeasurableSet S) : ContDiffAt ℝ ∞ (pot S) 0 := by
  have hm : Measurable (S.indicator (1 : Vec n → ℝ)) := measurable_const.indicator hs
  apply (envelope n).smooth (k := 0) hm
  · intro z
    by_cases hz : z ∈ S <;> simp [hz]
  · simp [Laplace.domain]

end HD44.Six.Counts.SparseRank.TrialPoly
