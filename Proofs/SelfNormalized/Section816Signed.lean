import SelfNormalized.Section812StripMax

/-! Both signs of the critical value, including a zero resampled denominator. -/
open Real MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {n p : ℕ}
set_option maxHeartbeats 1200000

theorem column_le_positive_quad (x : Rows n p) (s : Fin p → ℝ) (w : Vec n) (j : Fin p) (t : ℝ)
    (hq : 0 < quadr x w j) (hn : 0 < n) (hs : 0 < s j) :
    column (resample x w) j ≤ t ↔ linStat x s w j ≤ t * Real.sqrt (1 + quadDev x s w j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < Real.sqrt n * s j := mul_pos (Real.sqrt_pos.mpr hn') hs
  have hQ : 0 ≤ quadr x w j := Finset.sum_nonneg fun i _ => by positivity
  have h1 : 1 + quadDev x s w j = quadr x w j / (n * s j ^ 2) := by unfold quadDev; ring
  have hsq : Real.sqrt (quadr x w j / (n * s j ^ 2)) = Real.sqrt (quadr x w j) / (Real.sqrt n * s j) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul hn'.le, Real.sqrt_sq hs.le]
  rw [column_resample_eq, h1, hsq, linStat, mul_div_assoc', div_le_div_iff_of_pos_right hc]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hq)]

/-- The strip of coordinate `j`. -/
def signedStripSet (y : Rows n p) (s : ℝ) (j : Fin p) : Set (Vec n) :=
  {w | |linStat y (natScale y) w j - s * (1 + quadDev y (natScale y) w j / 2)| ≤
    |s| * quadDev y (natScale y) w j ^ 2 / 2}

/-- The strip at the maximum level: one strip per retained coordinate. -/
def signedStripMax (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) : ℝ :=
  ∑ j ∈ S, (sample ν n).real (signedStripSet y s j)

/-- Off its strip, a column exceeds `s` iff its lift does. -/
theorem column_iff_signed_lift (y : Rows n p) (s : ℝ) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (w : Vec n) (j : Fin p) (hw : w ∉ signedStripSet y s j) :
    s < column (resample y w) j ↔ s ≤ liftAll y s w j := by
  have hsc : ∀ j, 0 < natScale y j := fun j =>
    Real.sqrt_pos.mpr (div_pos (hD j) (Nat.cast_pos.mpr hn))
  have hlv : liftAll y s w j - s =
      linStat y (natScale y) w j - s * (1 + quadDev y (natScale y) w j / 2) := by
    have := liftVec_sub_eq y (fun l : Fin 1 => j) hn hD s w 0
    simpa [liftAll, liftVec, liftA, liftR] using this
  simp only [signedStripSet, Set.mem_setOf_eq, not_le] at hw

  have hq : 0 < quadr y w j := by
    by_contra! h0
    have hQ : 0 ≤ quadr y w j := Finset.sum_nonneg fun i _ => by positivity
    have ze := le_antisymm h0 hQ
    have hall : ∀ i, w i * dev y i j = 0 := by
      intro i
      have hle : (w i * dev y i j) ^ 2 ≤ quadr y w j := by
        unfold quadr
        have := Finset.single_le_sum (f := fun i => w i ^ 2 * dev y i j ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        simpa [mul_pow] using this
      rw [ze] at hle
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hle (sq_nonneg _))
    have hN : numer y w j = 0 := by unfold numer; simp [hall]

    unfold quadDev linStat at hw
    rw [ze,hN,zero_div,zero_div,zero_sub,zero_sub,abs_neg,abs_mul] at hw
    norm_num at hw
    rw [abs_of_pos (by norm_num : 0 < (1:ℝ)/2)] at hw
    linarith
  obtain ⟨lo,hi⟩:=sqrt_sandwich (quadDev_ge y (natScale y) w j hn (hsc j))
  set d:=quadDev y (natScale y) w j
  have bd : |s * √(1+d) - s * (1+d/2)| ≤ |s| * d^2 / 2 := by
    rw [←mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr hi),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [lo]) (abs_nonneg s)
  have e := column_le_positive_quad y (natScale y) w j s hq hn (hsc j)
  rw [← not_le, e, not_le]
  rcases lt_abs.mp hw with h|h
  · exact iff_of_true (by linarith only [(abs_le.mp bd).2,h]) (by linarith only [h,hlv,abs_nonneg s,sq_nonneg d,mul_nonneg (abs_nonneg s) (sq_nonneg d)])
  · exact iff_of_false (by linarith only [(abs_le.mp bd).1,h]) (by linarith only [h,hlv,mul_nonneg (abs_nonneg s) (sq_nonneg d)])

/-- **Fitted CDF against the lifted CDF**: one strip per retained coordinate. -/
theorem fit_vs_signed_lift (ν : ProbabilityMeasure ℝ) (c : ℝ) (y : Rows n p) (s : ℝ)
    (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) :
    |retainedFitCDF ν c y s - maskCDF (sample ν n) (keepColumns c y) (liftInd y s) s| ≤
      signedStripMax ν y s (keepColumns c y) := by
  classical
  set S := keepColumns c y
  set μ := sample ν n
  set A := {w : Vec n | ∀ j ∈ S, column (resample y w) j ≤ s}
  set B := {w : Vec n | ∀ j ∈ S, liftInd y s w j ≤ s}
  set U := ⋃ j ∈ S, signedStripSet y s j
  have eA : retainedFitCDF ν c y s = μ.real A := by
    unfold retainedFitCDF; congr 1; ext w; simp [A, S, mem_keep]
  have eB : maskCDF μ S (liftInd y s) s = μ.real B := rfl
  have hAB : A ⊆ B ∪ U := fun w hw => by
    by_cases hu : w ∈ U
    · exact Or.inr hu
    · left
      intro j hj
      have hj' : w ∉ signedStripSet y s j := fun h => hu (Set.mem_biUnion hj h)
      rw [liftInd_le_iff, ← not_le, ← column_iff_signed_lift y s hn hD w j hj', not_lt]
      exact hw j hj
  have hBA : B ⊆ A ∪ U := fun w hw => by
    by_cases hu : w ∈ U
    · exact Or.inr hu
    · left
      intro j hj
      have hj' : w ∉ signedStripSet y s j := fun h => hu (Set.mem_biUnion hj h)
      have := hw j hj
      rw [liftInd_le_iff, ← not_le, ← column_iff_signed_lift y s hn hD w j hj', not_lt] at this
      exact this
  have hU : μ.real U ≤ signedStripMax ν y s S := measureReal_biUnion_finset_le _ _
  have m1 := (measureReal_mono hAB (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := (measureReal_mono hBA (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [eA, eB, abs_le]; constructor <;> linarith

end OrdinaryWildThreeHalves.Section811
