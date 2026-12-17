import Wild45.Sandwich
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/- These brackets use the left quantile. No smoothness or strict
monotonicity of a sample bootstrap CDF is required. -/
theorem inf_bracket {F : ℝ → ℝ} (m : Monotone F)
    {l r a : ℝ} (lo : F l < a) (hi : a ≤ F r) :
    l ≤ sInf {t | a ≤ F t} ∧ sInf {t | a ≤ F t} ≤ r := by
  have lb : ∀ t ∈ {t | a ≤ F t}, l ≤ t := by
    intro t ht
    exact le_of_not_gt (fun h => (not_le.mpr lo) (le_trans ht (m h.le)))
  exact ⟨le_csInf ⟨r,hi⟩ lb, csInf_le ⟨l,lb⟩ hi⟩

theorem single_bracket (ν : ProbabilityMeasure ℝ) (T : Target) (y : Rows n 1)
    {t δ : ℝ} (lo : firstT T ν y (t-δ) < a) (hi : a ≤ firstT T ν y (t+δ)) :
    |critical (.single T ν) η a y - t| ≤ δ := by
  have v := inf_bracket (first_mono T ν y) lo hi
  change |sInf {s | a ≤ firstT T ν y s} - t| ≤ δ
  exact abs_le.mpr ⟨by linarith [v.1],by linarith [v.2]⟩

theorem level_bracket (ν : ProbabilityMeasure ℝ) (T : Target) (y : Rows n 1)
    (ep : 0 < η) {l r : ℝ} (hl : l ∈ Set.Icc (η/2) (1-η/2))
    (hr : r ∈ Set.Icc (η/2) (1-η/2)) (lo : againT T ν y l < a)
    (hi : a ≤ againT T ν y r) :
    l ≤ calibratedLevel (wild ν) T y η a ∧ calibratedLevel (wild ν) T y η a ≤ r := by
  classical
  let S := admissibleT T ν y η a
  have mr : r ∈ S := ⟨hr,hi⟩
  have ne : S.Nonempty := ⟨r,mr⟩
  have lb : ∀ b ∈ S, l ≤ b := by
    intro b h
    by_contra! bl
    have e := again_increasing T ν y ((half_pos ep).trans_le h.1.1) bl.le
      (hl.2.trans (by linarith))
    exact not_le.mpr lo (h.2.trans e)
  have eq : calibratedLevel (wild ν) T y η a = sInf S := by
    unfold calibratedLevel
    exact if_pos ne
  rw [eq]
  exact ⟨le_csInf ne lb,csInf_le ⟨l,lb⟩ mr⟩

/-- Four pointwise inequalities suffice for the recomputed double cutoff. -/
theorem double_bracket (ν : ProbabilityMeasure ℝ) (T : Target) (y : Rows n 1)
    (ep : 0 < η) {l r t δ : ℝ} (hl : l ∈ Set.Icc (η/2) (1-η/2))
    (hr : r ∈ Set.Icc (η/2) (1-η/2)) (lo : againT T ν y l < a)
    (hi : a ≤ againT T ν y r) (fl : firstT T ν y (t-δ) < l)
    (fr : r ≤ firstT T ν y (t+δ)) :
    |critical (.doubleFit T ν) η a y - t| ≤ δ := by
  obtain ⟨h1,h2⟩ := level_bracket ν T y ep hl hr lo hi
  exact single_bracket (η:=η) ν T y (fl.trans_le h1) (h2.trans fr)

theorem rank_bracket (ν : ProbabilityMeasure ℝ) (y : Rows n 1)
    {t δ : ℝ} (lo : rankCDF ν y (t-δ) < a) (hi : a ≤ rankCDF ν y (t+δ)) :
    |rankCut ν y a - t| ≤ δ := by
  have m : Monotone (rankCDF ν y) :=
    fun _ _ h => measureReal_mono (fun _ hw => le_trans hw h)
  obtain ⟨h1,h2⟩ := inf_bracket m lo hi
  unfold rankCut
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem two_run_bracket (ν₁ ν₂ : ProbabilityMeasure ℝ) (y : Rows n 1)
    {t v δ : ℝ} (l₁ : rankCDF ν₁ y (t-3*δ/13) < a)
    (r₁ : a ≤ rankCDF ν₁ y (t+3*δ/13)) (l₂ : rankCDF ν₂ y (v-3*δ/13) < a)
    (r₂ : a ≤ rankCDF ν₂ y (v+3*δ/13)) :
    |critical (.twoRun ν₁ ν₂) η a y - combine t v| ≤ δ := by
  obtain ⟨l,r⟩ := abs_le.mp (rank_bracket ν₁ y l₁ r₁)
  obtain ⟨s,w⟩ := abs_le.mp (rank_bracket ν₂ y l₂ r₂)
  simp only [critical,combine]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Wild45
#print axioms Wild45.double_bracket
#print axioms Wild45.two_run_bracket
