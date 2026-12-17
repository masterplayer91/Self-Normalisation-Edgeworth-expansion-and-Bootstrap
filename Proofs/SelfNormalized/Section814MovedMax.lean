/-
  The moved experiment (row-sum shift `Σᵢ αᵢwᵢ + βᵢ(wᵢ²−1)`) with the strip paid once per
  coordinate at the maximum level, as `retained_exact_d2` does for the retained columns:
  * `movedAll`, `movedInd`, `moved_orthant_eq_mask`: exceedance coding of the moved lift;
  * `movedStripSet`, `movedNeg`, `movedStripMax`;
  * `moved_iff_lift`: off its strip, a moved column exceeds `s` iff its moved lift does;
  * `moved_vs_lift`, `moved_exact2`: the moved sieve against the moved-covariance Gaussian with
    error `movedStripMax + movedRest` (lift errors, top corrections over `J ⊆ S`, level).
-/
import SelfNormalized.Section814CorrReduce
import SelfNormalized.Section812MovedFull

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (bil)

variable {n p : ℕ}

/-- The global moved lifted vector at level `s`. -/
def movedAll (y : Rows n p) (s : ℝ) (α β : Vec n) (w : Vec n) : Fin p → ℝ :=
  liftVec (movedA y id α) (movedR y id s β) w

theorem movedVec_enum (y : Rows n p) (s : ℝ) (α β : Vec n) (J : Finset (Fin p)) (w : Vec n)
    (l : Fin J.card) :
    liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) s β) w l =
      movedAll y s α β w (enumJ J l) := rfl

/-- Exceedance coding of the moved lift. -/
def movedInd (y : Rows n p) (s : ℝ) (α β : Vec n) (w : Vec n) : Fin p → ℝ :=
  fun j => if s ≤ movedAll y s α β w j then s + 1 else s - 1

theorem movedInd_measurable (y : Rows n p) (s : ℝ) (α β : Vec n) (j : Fin p) :
    Measurable fun w => movedInd y s α β w j := by
  unfold movedInd
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const
    ((measurable_pi_apply j).comp (liftVec_measurable (movedA y id α) (movedR y id s β)))

theorem movedInd_lt_iff (y : Rows n p) (s : ℝ) (α β : Vec n) (w : Vec n) (j : Fin p) :
    s < movedInd y s α β w j ↔ s ≤ movedAll y s α β w j := by
  unfold movedInd; split_ifs with h
  · simp [h]
  · simp [h]

theorem movedInd_le_iff (y : Rows n p) (s : ℝ) (α β : Vec n) (w : Vec n) (j : Fin p) :
    movedInd y s α β w j ≤ s ↔ movedAll y s α β w j < s := by
  rw [← not_lt, movedInd_lt_iff, not_le]

theorem moved_orthant_eq_mask (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (α β : Vec n)
    (S J : Finset (Fin p)) (hJ : J ⊆ S) :
    maskMass (sample ν n) S (movedInd y s α β) J s =
      (sample ν n).real (liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) s β) ⁻¹'
        orthant (fun _ => s)) := by
  unfold maskMass
  rw [if_pos hJ]
  congr 1
  ext w
  simp only [exceed, Set.mem_setOf_eq, Set.mem_preimage, SelfNormalized.GaussianOrthant.orthant]
  rw [forall_mem_enum J (fun j => s < movedInd y s α β w j)]
  simp_rw [movedInd_lt_iff, movedVec_enum]

/-- The moved strip of coordinate `j`. -/
def movedStripSet (y : Rows n p) (s : ℝ) (α β : Vec n) (j : Fin p) : Set (Vec n) :=
  {w | |movedAll y s α β w j - s| ≤ |s - liftSum α β w| * quadDev y (natScale y) w j ^ 2 / 2 +
    |liftSum α β w * quadDev y (natScale y) w j| / 2}

/-- The shift overshoot event. -/
def movedNeg (s : ℝ) (α β : Vec n) : Set (Vec n) := {w | s - liftSum α β w < 0}

/-- The moved strip at the maximum level. -/
def movedStripMax (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) : ℝ :=
  ∑ j ∈ S, (sample ν n).real (movedStripSet y s α β j) + (sample ν n).real (movedNeg s α β)

/-- **Off its strip, a moved column exceeds `s` iff its moved lift does.** -/
theorem moved_iff_lift (y : Rows n p) (s : ℝ) (α β : Vec n) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (w : Vec n) (j : Fin p)
    (hu : 0 ≤ s - liftSum α β w) (hw : w ∉ movedStripSet y s α β j) :
    s < movedCols y α β w j ↔ s ≤ movedAll y s α β w j := by
  set L := liftSum α β w
  set sc := natScale y
  have hsc : ∀ j, 0 < sc j := fun j => Real.sqrt_pos.mpr (div_pos (hD j) (Nat.cast_pos.mpr hn))
  set V := movedAll y s α β w j
  set q := quadDev y sc w j
  have hV : V - s + L * q / 2 = linStat y sc w j - (s - L) * (1 + q / 2) := by
    have h1 := liftVec_sub_eq y (id : Fin p → Fin p) hn hD s w j
    have h2 : V = liftVec (liftA y id) (liftR y id s) w j + L := by
      simp only [V, movedAll, liftVec, movedA, movedR]
      exact liftSum_add _ _ _ _ _
    rw [h2]
    have : liftVec (liftA y id) (liftR y id s) w j = linStat y sc w j -
        s * (1 + q / 2) + s := by simp only [id] at h1; linarith
    rw [this]; ring
  have side := column_lift_sandwich y sc w j hu hn (hsc j)
  simp only [movedStripSet, Set.mem_setOf_eq, not_le] at hw
  change |s - L| * q ^ 2 / 2 + |L * q| / 2 < |V - s| at hw
  have ha : |s - L| = s - L := abs_of_nonneg hu
  rw [ha] at hw
  have hq0 : 0 ≤ (s - L) * q ^ 2 / 2 := by positivity
  have hq1 := le_abs_self (L * q)
  have hq2 := neg_abs_le (L * q)
  have hcol : movedCols y α β w j = column (resample y w) j + L := rfl
  rw [hcol]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hlow : ¬ (linStat y sc w j ≤ (s - L) * (1 + q / 2) - (s - L) * q ^ 2 / 2) := fun hl =>
      absurd (side.1 hl) (not_le.mpr (by linarith))
    push_neg at hlow
    have habs : |V - s| = s - V := by rw [abs_of_neg (by linarith)]; ring
    rw [habs] at hw
    linarith
  · intro h
    by_contra hc
    push_neg at hc
    have hup := side.2 (by linarith)
    have habs : |V - s| = V - s := abs_of_nonneg (by linarith)
    rw [habs] at hw
    linarith

/-- **Moved CDF against the moved lifted CDF**: one strip per retained coordinate. -/
theorem moved_vs_lift (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) :
    |maskCDF (sample ν n) S (movedCols y α β) s - maskCDF (sample ν n) S (movedInd y s α β) s| ≤
      movedStripMax ν y s α β S := by
  classical
  set μ := sample ν n
  set A := {w : Vec n | ∀ j ∈ S, movedCols y α β w j ≤ s}
  set B := {w : Vec n | ∀ j ∈ S, movedInd y s α β w j ≤ s}
  set U := (⋃ j ∈ S, movedStripSet y s α β j) ∪ movedNeg s α β
  have eA : maskCDF μ S (movedCols y α β) s = μ.real A := rfl
  have eB : maskCDF μ S (movedInd y s α β) s = μ.real B := rfl
  have key : ∀ w ∉ U, ∀ j ∈ S, (s < movedCols y α β w j ↔ s ≤ movedAll y s α β w j) := by
    intro w hu j hj
    have h1 : w ∉ movedStripSet y s α β j := fun h => hu (Or.inl (Set.mem_biUnion hj h))
    have h2 : 0 ≤ s - liftSum α β w := by
      by_contra h; push_neg at h; exact hu (Or.inr h)
    exact moved_iff_lift y s α β hn hD w j h2 h1
  have hAB : A ⊆ B ∪ U := fun w hw => by
    by_cases hu : w ∈ U
    · exact Or.inr hu
    · left
      intro j hj
      rw [movedInd_le_iff, ← not_le, ← key w hu j hj, not_lt]
      exact hw j hj
  have hBA : B ⊆ A ∪ U := fun w hw => by
    by_cases hu : w ∈ U
    · exact Or.inr hu
    · left
      intro j hj
      have := hw j hj
      rw [movedInd_le_iff, ← not_le, ← key w hu j hj, not_lt] at this
      exact this
  have hU : μ.real U ≤ movedStripMax ν y s α β S :=
    (measureReal_union_le _ _).trans (add_le_add_right (measureReal_biUnion_finset_le _ _) _)
  have m1 := (measureReal_mono hAB (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := (measureReal_mono hBA (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [eA, eB, abs_le]; constructor <;> linarith

/-- **Law transfer for any lifted rows** through a factor of their lifted covariance. -/
theorem gV_law_integral (ν : ProbabilityMeasure ℝ) (Ar Rr : Fin (p + 1) → Vec n)
    (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCov ν Ar Rr j l)
    {F : (Fin (p + 1) → ℝ) → ℝ} (hF : Measurable F) :
    ∫ x, F (gaussVec ν Ar Rr x)
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ g, F (subObs A' id g) ∂(stdPi (Fin (p + 1))) := by
  have hcov : ∀ r : Fin (p + 1) → ℝ, ∑ m, (∑ l, r l * A' (id l) m) ^ 2 =
      ∑ i, ((∑ j, r j * (Ar j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * Rr j i)) ^ 2 +
        (∑ j, r j * (Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
          (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * Rr j i)) ^ 2) := fun r => by
    rw [quad_rows, ← qf_liftCov_rows ν Ar Rr hσ r]
    simp only [qf, id]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hA']
  have hV : gaussVec ν Ar Rr = rowVec
      (fun i j => Ar j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * Rr j i)
      (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * Rr j i) := by
    funext x; exact gaussVec_eq_rowVec ν _ _ x
  have hlaw := subObs_law A' id _ _ hcov
  rw [hV, ← integral_map (rowVec_measurable _ _).aemeasurable hF.aestronglyMeasurable, ← hlaw,
    integral_map (subObs_measurable A' id).aemeasurable hF.aestronglyMeasurable]

theorem gV_exInd_eq (ν : ProbabilityMeasure ℝ) (Ar Rr : Fin (p + 1) → Vec n) (s : ℝ)
    (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCov ν Ar Rr j l) (U : Finset (Fin (p + 1))) :
    ∫ x, exInd (gaussVec ν Ar Rr) s U x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (stdPi (Fin (p + 1))).real {g | ∀ j ∈ U, s ≤ subObs A' id g j} := by
  rw [exceed_real_eq_integral A' s U]
  exact gV_law_integral ν Ar Rr A' hσ hA' (F := exInd (fun v => v) s U)
    (exInd_measurable measurable_id s U)

/-- **Bonferroni tail of a weight `W` (any lifted rows) by the sample block probabilities up to size `2m`.** -/
theorem gV_tail_sample (ν : ProbabilityMeasure ℝ) (Ar Rr : Fin (p + 1) → Vec n) (s : ℝ)
    (S : Finset (Fin (p + 1))) (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCov ν Ar Rr j l) {W : (Fin n → ℝ × ℝ) → ℝ}
    (hW : Integrable W (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)))
    (hW2 : Integrable (fun x => W x ^ 2)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)))
    (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑ J ∈ S.powersetCard m, ∫ x, |W x| * exInd (gaussVec ν Ar Rr) s J x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      (c * ∫ x, W x ^ 2 ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * ∑ u ∈ Icc m (2 * m), (4 : ℝ) ^ u * ∑ U ∈ (univ : Finset (Fin (p + 1))).powersetCard u,
          (if U ⊆ S then (stdPi (Fin (p + 1))).real {g | ∀ j ∈ U, s ≤ subObs A' id g j} else 0)) / 2 := by
  classical
  set μ := Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  set V := gaussVec ν Ar Rr
  have hVm : Measurable V := gaussVec_measurable ν Ar Rr
  have hInd : ∀ U, Integrable (exInd V s U) μ := fun U =>
    (integrable_const (1 : ℝ)).mono' (exInd_measurable hVm s U).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg _ s U x)]; exact exInd_le_one _ s U x)
  have hWa : ∀ J, Integrable (fun x => if J ⊆ S then |W x| * exInd V s J x else 0) μ := fun J => by
    by_cases h : J ⊆ S
    · simp only [h, if_true]
      have := hW.abs.bdd_mul' (c := 1) (exInd_measurable hVm s J).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg V s J x)]; exact exInd_le_one V s J x)
      simpa [mul_comm] using this
    · simp only [h, if_false]; exact integrable_zero _ _ _
  have hIi : ∀ U, Integrable (fun x => if U ⊆ S then exInd V s U x else 0) μ := fun U => by
    by_cases h : U ⊆ S
    · simp only [h, if_true]; exact hInd U
    · simp only [h, if_false]; exact integrable_zero _ _ _
  have step1 : ∑ J ∈ S.powersetCard m, ∫ x, |W x| * exInd V s J x ∂μ =
      ∫ x, ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard m,
        (if J ⊆ S then |W x| * exInd V s J x else 0) ∂μ := by
    rw [integral_finset_sum _ fun J _ => hWa J, sumS_eq_univ]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J ⊆ S
    · simp only [h, if_true]
    · simp [h]
  set R := fun x => ∑ u ∈ Icc m (2 * m), (4 : ℝ) ^ u *
    ∑ U ∈ (univ : Finset (Fin (p + 1))).powersetCard u, (if U ⊆ S then exInd V s U x else 0)
  have hR : Integrable R μ :=
    integrable_finset_sum _ fun u _ => (integrable_finset_sum _ fun U _ => hIi U).const_mul _
  have hpt : ∀ x, ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard m,
      (if J ⊆ S then |W x| * exInd V s J x else 0) ≤ (c * W x ^ 2 + c⁻¹ * R x) / 2 := fun x => by
    have e1 : ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard m,
        (if J ⊆ S then |W x| * exInd V s J x else 0) =
        |W x| * ((exCount V s S x).choose m : ℝ) := by
      rw [← count_univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs <;> simp
    have e2 : R x = ∑ u ∈ Icc m (2 * m), (4 : ℝ) ^ u * ((exCount V s S x).choose u : ℝ) := by
      simp only [R]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [count_univ]
    rw [e1, e2]
    have hb : (0 : ℝ) ≤ ((exCount V s S x).choose m : ℝ) := Nat.cast_nonneg _
    have h1 := amgm_pt (a := W x) hc hb
    have h2 := card_sq_le_sum (exCount V s S x) m
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc.le)
    linarith
  have hint : Integrable (fun x => (c * W x ^ 2 + c⁻¹ * R x) / 2) μ :=
    ((hW2.const_mul c).add (hR.const_mul c⁻¹)).div_const 2
  have step2 := integral_mono (integrable_finset_sum _ fun J _ => hWa J) hint hpt
  have e3 : ∫ x, (c * W x ^ 2 + c⁻¹ * R x) / 2 ∂μ = (c * ∫ x, W x ^ 2 ∂μ + c⁻¹ * ∫ x, R x ∂μ) / 2 := by
    rw [integral_div, integral_add (hW2.const_mul c) (hR.const_mul c⁻¹), integral_const_mul,
      integral_const_mul]
  have e4 : ∫ x, R x ∂μ = ∑ u ∈ Icc m (2 * m), (4 : ℝ) ^ u *
      ∑ U ∈ (univ : Finset (Fin (p + 1))).powersetCard u,
        (if U ⊆ S then (stdPi (Fin (p + 1))).real {g | ∀ j ∈ U, s ≤ subObs A' id g j} else 0) := by
    simp only [R]
    rw [integral_finset_sum _ fun u _ => (integrable_finset_sum _ fun U _ => hIi U).const_mul _]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_const_mul, integral_finset_sum _ fun U _ => hIi U]
    congr 1
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases h : U ⊆ S
    · simp only [h, if_true]; exact gV_exInd_eq ν Ar Rr s A' hσ hA' U
    · simp [h]
  rw [e3, e4] at step2
  rw [step1]; exact step2

/-- The strip-free error of the moved sieve. -/
def movedRest (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) (k : ℕ) (A'' : Matrix (Fin p) (Fin p) ℝ)
    (Elift : Finset (Fin p) → ℝ) : ℝ :=
  2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, liftOnly S Elift J) +
    (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
      if J ⊆ S then |movedCJ ν y s α β J| else 0) +
    2 * levelF (fun J => maskMass (standardArray p) S (correlatedObservation A'') J s) (k + 1)

/-- **The moved sieve, strip at the maximum level.** -/
theorem moved_exact2 (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (α β : Vec n)
    (S : Finset (Fin p)) (k : ℕ) (A'' : Matrix (Fin p) (Fin p) ℝ)
    (Elift : Finset (Fin p) → ℝ) (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA'' : ∀ j l, ∑ m, A'' j m * A'' l m = movedCovG ν y s α β j l)
    (hdiag : ∀ l, ∑ m, A'' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (movedA y (enumJ J) α) (movedR y (enumJ J) s β) ⁻¹'
          orthant (fun _ => s)) - movedEdgeW ν y s α β J| ≤ Elift J) :
    |maskCDF (sample ν n) S (movedCols y α β) s -
        maskCDF (standardArray p) S (correlatedObservation A'') s -
        corrSum S (movedCJ ν y s α β) k| ≤
      movedStripMax ν y s α β S + movedRest ν y s α β S k A'' Elift := by
  classical
  set CE := movedCJ ν y s α β
  set eE := liftOnly S Elift
  set F : Finset (Fin p) → ℝ := fun J => if J ⊆ S then movedEdgeW ν y s α β J else 0
  set M := fun J => maskMass (standardArray p) S (correlatedObservation A'') J s
  have hdec : ∀ J, J ⊆ S → F J - M J - CE J = 0 := fun J hJ => by
    simp only [F, M, hJ, if_true]
    rw [mask_gauss_enum A'' S J hJ, movedEdgeW,
      exact_weight ν A'' (enumJ J) _ _ hσ
        (fun j l => (hA'' _ _).trans (movedCov_enum ν y s α β _ j l).symm)
        (fun l => hdiag _) s]
    simp only [CE, movedCJ]; ring
  have herr : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (sample ν n) S (movedInd y s α β) J s - F J| ≤ eE J := fun J hJ hc => by
    simp only [F, eE, liftOnly, hJ, if_true]
    rw [moved_orthant_eq_mask ν y s α β S J hJ]
    exact (hlift J hJ hc).trans (le_abs_self _)
  have htop : ∀ J, J.card = k + 1 → J ⊆ S → |F J - M J| ≤ (if J ⊆ S then |CE J| else 0) :=
      fun J _ hJ => by
    rw [if_pos hJ, show F J - M J = CE J by linarith [hdec J hJ]]
  have he : ∀ J, 0 ≤ eE J := fun J => by
    simp only [eE, liftOnly]; split_ifs <;> positivity
  have hF0 : ∀ J, ¬ J ⊆ S → F J = 0 := fun J hJ => by simp [F, hJ]
  have key := mask_expansion_bound ν A'' S (movedInd y s α β) (movedInd_measurable y s α β) s F eE
    (fun J => if J ⊆ S then |CE J| else 0) k hF0 herr htop he
    (fun J => by dsimp only; split_ifs <;> positivity)
  have hsum : ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (F J - M J) = corrSum S CE k := by
    unfold corrSum
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J ⊆ S
    · simp only [h, if_true]; linarith [hdec J h]
    · simp [F, M, maskMass, h]
  rw [hsum] at key
  have hfit := moved_vs_lift ν y s α β S hn hD
  set R := maskCDF (sample ν n) S (movedCols y α β) s
  set ML := maskCDF (sample ν n) S (movedInd y s α β) s
  set MG := maskCDF (standardArray p) S (correlatedObservation A'') s
  have e : R - MG - corrSum S CE k = (R - ML) + (ML - (MG + corrSum S CE k)) := by ring
  rw [e]
  refine (abs_add _ _).trans ?_
  unfold movedRest
  exact add_le_add hfit key

/-- The moved cubic correction as a Gaussian integral. -/
theorem movedCJ_eqG (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (α β : Vec n)
    (J : Finset (Fin p)) :
    movedCJ ν y s α β J = ∫ x, cubW ν x * exInd (gaussVec ν (movedA y id α) (movedR y id s β)) s J x
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  unfold movedCJ edgeCorr
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cubW, exInd]
  congr 1
  have hv : rowVec (fun i j => movedA y (enumJ J) α j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      movedR y (enumJ J) s β j i)
      (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * movedR y (enumJ J) s β j i) x =
      fun l => gaussVec ν (movedA y id α) (movedR y id s β) x (enumJ J l) := by
    rw [← gaussVec_eq_rowVec]; rfl
  rw [hv]
  by_cases h : ∀ j ∈ J, s ≤ gaussVec ν (movedA y id α) (movedR y id s β) x j
  · rw [if_pos h, Set.indicator_of_mem]; · rfl
    exact (forall_mem_enum J _).mp h
  · rw [if_neg h, Set.indicator_of_not_mem]
    intro hm; exact h ((forall_mem_enum J (fun j => s ≤ gaussVec ν (movedA y id α)
      (movedR y id s β) x j)).mpr hm)

set_option maxHeartbeats 1000000 in
/-- **`movedRest` on the population sieve.** -/
theorem movedRest_le_pop (ν : ProbabilityMeasure ℝ) (y : Rows n (p + 1)) (s : ℝ) (α β : Vec n)
    (S : Finset (Fin (p + 1))) (k : ℕ) (A' A'' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (Elift : Finset (Fin (p + 1)) → ℝ)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = movedCovG ν y s α β j l)
    {Kq' σ0' C η' δ' E a z c : ℝ} (hσ0' : 0 < σ0') (hdiag' : ∀ j, σ0' ^ 2 ≤ ∑ m, A'' j m ^ 2)
    (hspec' : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A'' j l) ^ 2 ≤ Kq' * ∑ j, u j ^ 2)
    (hK' : 0 < Kq') (hC : 0 ≤ C) (ep' : 0 < η') (hδ' : 0 < δ') (hE : 0 ≤ E) (ha : 0 ≤ a)
    (central' : η' ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A'' id g j ≤ s - δ'})
    (hJ : ∀ J, J ⊆ S → J.card ≤ k + 1 → |Elift J| ≤
      E * (C ^ J.card * (stdPi (Fin (p + 1))).real {g | ∀ j ∈ J, s ≤ subObs A'' id g j}) + a)
    (hz : 4 ≤ z) (hc : 0 < c)
    {lamP KP δ : ℝ} (hlP : 0 < lamP) (hKP : 0 < KP) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 16)
    (hblock : ∀ U, U ⊆ S → k + 1 ≤ U.card → U.card ≤ 2 * (k + 1) →
      (∀ x, lamP * (∑ i, (x i) ^ 2) ≤ bil (popBlock A'' U) x x) ∧
      (∀ x, bil (popBlock A'' U) x x ≤ KP * (∑ i, (x i) ^ 2)) ∧
      gramDiscrepancy (popBlock A' U) (popBlock A'' U) ≤ δ * lamP)
    (hprice : ∀ K : ℕ, k + 1 ≤ K → K ≤ 2 * (k + 1) →
      16 * δ * ((lamP⁻¹ * ((K : ℝ) * (|s| + 1) ^ 2)) / 2 +
        K * Real.log (Real.sqrt (π / (KP⁻¹ / 2))) + 2 * (K : ℝ) * Real.log (Real.sqrt 2)) ≤ 1) :
    movedRest ν y s α β S k A' Elift ≤
      2 * (E * exp (((1 + C) ^ (Kq' / σ0' ^ 2) - 1) * (-log η')) + a * ((p : ℝ) + 2) ^ (k + 1)) +
      (c * ∫ x, cubW ν x ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * (3 * (((k + 1 : ℕ) : ℝ) + 1) * (exp (((1 + z) ^ (Kq' / σ0' ^ 2) - 1) * (-log η')) *
          (4 / z) ^ (k + 1)))) / 2 +
      2 * (3 * (exp (((1 + z) ^ (Kq' / σ0' ^ 2) - 1) * (-log η')) / z ^ (k + 1))) := by
  classical
  have hz0 : 0 < z := by linarith
  have hA'g : ∀ j l, ∑ m, A' j m * A' l m = liftCov ν (movedA y id α) (movedR y id s β) j l :=
    fun j l => hA' j l
  have h1 := liftOnly_sum_le ν y s S k Elift A'' hσ0' hdiag' hspec' hK' hC ep' hδ' hE ha central' hJ
  have hT := gV_tail_sample ν (movedA y id α) (movedR y id s β) s S A' hσ hA'g
    (cubW_integrable ν) (cubW_sq_integrable ν) (k + 1) hc
  have hP := pair_sum_le (exp_pos _).le hz (k + 1) _ fun u hu1 hu2 =>
    sample_level_le A' A'' S s hσ0' hdiag' hspec' hK' ep' hδ' hz0 central' hlP hKP d0 d1
      (k + 1) (2 * (k + 1)) hblock hprice u hu1 hu2
  have h2 : (∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard (k + 1),
      if J ⊆ S then |movedCJ ν y s α β J| else 0) ≤
      ∑ J ∈ S.powersetCard (k + 1), ∫ x, |cubW ν x| *
        exInd (gaussVec ν (movedA y id α) (movedR y id s β)) s J x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [sumS_eq_univ S]
    apply Finset.sum_le_sum
    intro J _
    by_cases h : J ⊆ S
    · simp only [h, if_true]
      rw [movedCJ_eqG]
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [abs_mul, abs_of_nonneg (exInd_nonneg _ s J x)]
    · simp [h]
  have h3 := levelF_sample_le A' S s (k + 1)
  have h3' := sample_level_le A' A'' S s hσ0' hdiag' hspec' hK' ep' hδ' hz0 central' hlP hKP d0 d1
    (k + 1) (2 * (k + 1)) hblock hprice (k + 1) le_rfl (by omega)
  have h5 := mul_le_mul_of_nonneg_left hP (inv_nonneg.2 hc.le)
  unfold movedRest
  linarith

end Section811
end OrdinaryWildThreeHalves
