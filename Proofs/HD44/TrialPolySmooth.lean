import HD44.TrialPolyChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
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

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

def CoefBound (n : ℕ) (f : Score p) (B : ℝ) :=
  ∀ j, ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
    √(Dsize n p) * (∑ u : Fin r → Coord p, |entryD (f j) 0 r u|) ≤ B

theorem coeff_mass (h : CoefBound n f B) (j : Fin p) :
    ∑ i,|coefficients n f j i| ≤ B := by
  have h1 := h j 1 (by decide) (by decide)
  have h2 := h j 2 (by decide) (by decide)
  have h3 := h j 3 (by decide) (by decide)
  have b := (show 0 ≤ √(Dsize n p)*(∑ u : Fin 1 → Coord p, |entryD (f j) 0 1 u|) by
    positivity).trans h1
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [coefficients,abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    ←Finset.sum_div,←mul_sum]
  norm_num
  linarith

def polynomial (Y : Rows n p) (q t : ℝ) := face Y (chart Y q t)

theorem poly_meas (Y : Rows n p) (q t : ℝ) (j : Fin p) :
    Measurable (polynomial Y q t j) := face_meas ..

/-- A concrete radial fourth derivative estimate from entrywise partials. -/
theorem fourth (qp : 0 < q) (W : Cost covar ω j S) {v : ℝ} (hv : v ∈ unitSeg)
    (hf : ContDiffAt ℝ 4 (chart Y q t j) (v • direction Y ξ))
    (b : ∀ u,q*|entryD (chart Y q t j) (v • direction Y ξ) 4 u| ≤ W.w u) :
    q*|iteratedDerivWithin 4 (fun r : ℝ => chart Y q t j (r • direction Y ξ)) unitSeg v| ≤
      fitFourthBill Y ξ W.bill := by
  rw [fitFourthBill,W.eval]
  exact W.fourth qp hv hf b

theorem trial_path (qp : 0 < q) (W : Cost covar ω j S)
    (hf : ∀ v ∈ unitSeg, ContDiffAt ℝ 4 (chart Y q t j) (v • direction Y ξ))
    (b : ∀ v ∈ unitSeg,∀ u,q*|entryD (chart Y q t j) (v • direction Y ξ) 4 u| ≤ W.w u) :
    Nonempty (TrialPath Y ξ q t (polynomial Y q t j ξ) W.bill) := by
  have h0 := hf 0 ⟨le_rfl,zero_le_one⟩
  rw [zero_smul] at h0
  refine ⟨⟨fun v => chart Y q t j (v • direction Y ξ), ?_, face_cubic h0 Y ξ,
    line_smooth _ _ hf,fun v hv => fourth qp W hv (hf v hv) (b v hv)⟩⟩
  simp only [one_smul,chart_end]

theorem trial_smooth (qp : 0 < q)
    (hf : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∀ v ∈ unitSeg, ContDiffAt ℝ 4 (chart Y q t j) (v • direction Y ξ))
    (b : ∀ (ξ : Vec n), (∀ i, |ξ i| ≤ 4) → calm Y M 4 ξ → ∀ j : Fin p,
      ∃ W : Cost covar ω j S, ∀ v ∈ unitSeg,∀ u,
        q*|entryD (chart Y q t j) (v • direction Y ξ) 4 u| ≤ W.w u) :
    TrialSmooth Y ω q t M S (polynomial Y q t) := by
  intro ξ hw hz j
  obtain ⟨W,b⟩ := b ξ hw hz j
  exact ⟨W.bill,trial_path qp W (hf ξ hw hz j) b⟩

theorem moved_eq (Y : Rows n p) (q t H V s : ℝ) :
    moved Y q H V s (polynomial Y q t) =
      faceThreshold Y (labels p) (coefficients n (chart Y q t))
        (fun j => boundAt (trim Y) q t j+s*columnShift Y q H V j) := by
  simp only [polynomial,face_moved,chart_center]

end HD44.Six.Counts.SparseRank.TrialPoly
