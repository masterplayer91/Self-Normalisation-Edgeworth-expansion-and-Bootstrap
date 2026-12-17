/-
  The self-normalization strip at the maximum level (one strip per coordinate, as in the paper's
  (W4)), instead of one strip per intersection.
  * `liftAll`, `liftInd`: the global lifted vector and its exceedance coding
    (`exceed liftInd J s = {∀ j ∈ J, s ≤ liftAll_j}`);
  * `stripMax`: `Σ_{j ∈ S} P(strip_j)`;
  * `fit_vs_lift`: `|retainedFitCDF − P(∀ j ∈ S, liftAll_j < s)| ≤ stripMax`;
  * `mask_signed_sieve`, `mask_expansion_bound`: the signed sieve for an arbitrary measurable
    vector under the resampling law;
  * `retained_exact_d2`: the order-`d` retained comparison with errors `stripMax` +
    `Σ_J |Elift J|` (no per-intersection strips).
-/
import SelfNormalized.Section813ExactErr

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- The global lifted vector at threshold `s`. -/
def liftAll (y : Rows n p) (s : ℝ) (w : Vec n) : Fin p → ℝ :=
  liftVec (liftA y id) (liftR y id s) w

theorem liftVec_enum (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) (w : Vec n) (l : Fin J.card) :
    liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) w l = liftAll y s w (enumJ J l) := rfl

/-- Exceedance coding of the lifted vector. -/
def liftInd (y : Rows n p) (s : ℝ) (w : Vec n) : Fin p → ℝ :=
  fun j => if s ≤ liftAll y s w j then s + 1 else s - 1

theorem liftInd_measurable (y : Rows n p) (s : ℝ) (j : Fin p) :
    Measurable fun w => liftInd y s w j := by
  unfold liftInd
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const
    ((measurable_pi_apply j).comp (liftVec_measurable (liftA y id) (liftR y id s)))

theorem liftInd_lt_iff (y : Rows n p) (s : ℝ) (w : Vec n) (j : Fin p) :
    s < liftInd y s w j ↔ s ≤ liftAll y s w j := by
  unfold liftInd; split_ifs with h
  · simp [h]
  · simp [h]

theorem liftInd_le_iff (y : Rows n p) (s : ℝ) (w : Vec n) (j : Fin p) :
    liftInd y s w j ≤ s ↔ liftAll y s w j < s := by
  rw [← not_lt, liftInd_lt_iff, not_le]

/-- The lifted orthant mass of `J` is the exceedance mass of the coding. -/
theorem lift_orthant_eq_mask (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ)
    (S J : Finset (Fin p)) (hJ : J ⊆ S) :
    maskMass (sample ν n) S (liftInd y s) J s =
      (sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
        orthant (fun _ => s)) := by
  unfold maskMass
  rw [if_pos hJ]
  congr 1
  ext w
  simp only [exceed, Set.mem_setOf_eq, Set.mem_preimage, SelfNormalized.GaussianOrthant.orthant]
  rw [forall_mem_enum J (fun j => s < liftInd y s w j)]
  simp_rw [liftInd_lt_iff, liftVec_enum]

/-- The strip of coordinate `j`. -/
def stripSet (y : Rows n p) (s : ℝ) (j : Fin p) : Set (Vec n) :=
  {w | |linStat y (natScale y) w j - s * (1 + quadDev y (natScale y) w j / 2)| ≤
    s * quadDev y (natScale y) w j ^ 2 / 2}

/-- The strip at the maximum level: one strip per retained coordinate. -/
def stripMax (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) : ℝ :=
  ∑ j ∈ S, (sample ν n).real (stripSet y s j)

/-- Off its strip, a column exceeds `s` iff its lift does. -/
theorem column_iff_lift (y : Rows n p) (s : ℝ) (hs : 0 ≤ s) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (w : Vec n) (j : Fin p) (hw : w ∉ stripSet y s j) :
    s < column (resample y w) j ↔ s ≤ liftAll y s w j := by
  have hsc : ∀ j, 0 < natScale y j := fun j =>
    Real.sqrt_pos.mpr (div_pos (hD j) (Nat.cast_pos.mpr hn))
  have sw := exceed_lift_sandwich y (natScale y) {j} hs hn hsc w
  have hlv : liftAll y s w j - s =
      linStat y (natScale y) w j - s * (1 + quadDev y (natScale y) w j / 2) := by
    have := liftVec_sub_eq y (fun l : Fin 1 => j) hn hD s w 0
    simpa [liftAll, liftVec, liftA, liftR] using this
  simp only [stripSet, Set.mem_setOf_eq, not_le] at hw
  simp only [Finset.mem_singleton, forall_eq] at sw
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have h3 := sw.2.2 h
    have : ¬ s * (1 + quadDev y (natScale y) w j / 2) < linStat y (natScale y) w j := by
      intro h'; linarith
    obtain ⟨j', hj', hle⟩ := h3 this
    subst hj'
    linarith
  · intro h
    apply sw.1
    by_contra hc
    push_neg at hc
    have hz : linStat y (natScale y) w j - s * (1 + quadDev y (natScale y) w j / 2) = 0 := by
      linarith
    rw [hz, abs_zero] at hw
    have : 0 ≤ s * quadDev y (natScale y) w j ^ 2 / 2 := by positivity
    linarith

/-- **Fitted CDF against the lifted CDF**: one strip per retained coordinate. -/
theorem fit_vs_lift (ν : ProbabilityMeasure ℝ) (c : ℝ) (y : Rows n p) (s : ℝ) (hs : 0 ≤ s)
    (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) :
    |retainedFitCDF ν c y s - maskCDF (sample ν n) (keepColumns c y) (liftInd y s) s| ≤
      stripMax ν y s (keepColumns c y) := by
  classical
  set S := keepColumns c y
  set μ := sample ν n
  set A := {w : Vec n | ∀ j ∈ S, column (resample y w) j ≤ s}
  set B := {w : Vec n | ∀ j ∈ S, liftInd y s w j ≤ s}
  set U := ⋃ j ∈ S, stripSet y s j
  have eA : retainedFitCDF ν c y s = μ.real A := by
    unfold retainedFitCDF; congr 1; ext w; simp [A, S, mem_keep]
  have eB : maskCDF μ S (liftInd y s) s = μ.real B := rfl
  have hAB : A ⊆ B ∪ U := fun w hw => by
    by_cases hu : w ∈ U
    · exact Or.inr hu
    · left
      intro j hj
      have hj' : w ∉ stripSet y s j := fun h => hu (Set.mem_biUnion hj h)
      rw [liftInd_le_iff, ← not_le, ← column_iff_lift y s hs hn hD w j hj', not_lt]
      exact hw j hj
  have hBA : B ⊆ A ∪ U := fun w hw => by
    by_cases hu : w ∈ U
    · exact Or.inr hu
    · left
      intro j hj
      have hj' : w ∉ stripSet y s j := fun h => hu (Set.mem_biUnion hj h)
      have := hw j hj
      rw [liftInd_le_iff, ← not_le, ← column_iff_lift y s hs hn hD w j hj', not_lt] at this
      exact this
  have hU : μ.real U ≤ stripMax ν y s S := measureReal_biUnion_finset_le _ _
  have m1 := (measureReal_mono hAB (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m2 := (measureReal_mono hBA (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [eA, eB, abs_le]; constructor <;> linarith

/-- **Signed sieve for an arbitrary measurable vector under the resampling law.** -/
theorem mask_signed_sieve (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (S : Finset (Fin p)) (X : Vec n → Vec p) (xm : ∀ j, Measurable fun w => X w j) (t : ℝ)
    (F : Finset (Fin p) → ℝ) (k : ℕ) :
    |maskCDF (sample ν n) S X t -
        (maskCDF (standardArray p) S (correlatedObservation A) t +
          ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
            (F J - maskMass (standardArray p) S (correlatedObservation A) J t))| ≤
      (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        |maskMass (sample ν n) S X J t - F J|) +
        levelF (fun J => maskMass (sample ν n) S X J t) (k + 1) +
        levelF (fun J => maskMass (standardArray p) S (correlatedObservation A) J t) (k + 1) := by
  classical
  set γ := standardArray p
  haveI : IsProbabilityMeasure γ := Measure.pi.instIsProbabilityMeasure _
  set Y := correlatedObservation A
  have ym : ∀ j, Measurable (fun g => Y g j) := fun j => by
    simp only [Y]; unfold correlatedObservation; fun_prop
  set P := atoms (sample ν n) (maskPattern S X t)
  set G := atoms γ (maskPattern S Y t)
  have h := signed_sieve P G (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) F k
  have iP : intersection P = fun J => maskMass (sample ν n) S X J t :=
    funext fun J => mask_atoms (sample ν n) S X xm J t
  have iG : intersection G = fun J => maskMass γ S Y J t := funext fun J => mask_atoms γ S Y ym J t
  have eP : P ∅ = maskCDF (sample ν n) S X t := mask_atom_empty (sample ν n) S X t
  have eG : G ∅ = maskCDF γ S Y t := mask_atom_empty γ S Y t
  rw [iP, iG, eP, eG] at h
  exact h

/-- **Expansion bound for an arbitrary measurable vector.** -/
theorem mask_expansion_bound (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (S : Finset (Fin p)) (X : Vec n → Vec p) (xm : ∀ j, Measurable fun w => X w j) (t : ℝ)
    (F e g : Finset (Fin p) → ℝ) (k : ℕ)
    (hF0 : ∀ J, ¬ J ⊆ S → F J = 0)
    (herr : ∀ J, J ⊆ S → J.card ≤ k + 1 → |maskMass (sample ν n) S X J t - F J| ≤ e J)
    (htop : ∀ J, J.card = k + 1 → J ⊆ S →
      |F J - maskMass (standardArray p) S (correlatedObservation A) J t| ≤ g J)
    (he : ∀ J, 0 ≤ e J) (hg : ∀ J, 0 ≤ g J) :
    |maskCDF (sample ν n) S X t -
        (maskCDF (standardArray p) S (correlatedObservation A) t +
          ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
            (F J - maskMass (standardArray p) S (correlatedObservation A) J t))| ≤
      2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), g J) +
        2 * levelF (fun J => maskMass (standardArray p) S (correlatedObservation A) J t) (k + 1) := by
  classical
  set Pm := fun J => maskMass (sample ν n) S X J t
  set Gm := fun J => maskMass (standardArray p) S (correlatedObservation A) J t
  have base := mask_signed_sieve ν A S X xm t F k
  have hPF : ∀ i ∈ range (k + 2), ∀ J ∈ (univ : Finset (Fin p)).powersetCard i,
      |Pm J - F J| ≤ e J := by
    intro i hi J hJ
    have hc : J.card ≤ k + 1 := by
      rw [(Finset.mem_powersetCard.mp hJ).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hS : J ⊆ S
    · exact herr J hS hc
    · have : Pm J = 0 := by simp only [Pm, maskMass, if_neg hS]
      rw [this, hF0 J hS, sub_zero, abs_zero]; exact he J
  have s1 : ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, |Pm J - F J| ≤
      ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun J hJ => hPF i hi J hJ
  have s2 : levelF Pm (k + 1) ≤
      (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, e J) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), g J) + levelF Gm (k + 1) := by
    unfold levelF
    have hmem : k + 1 ∈ range (k + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have sub := Finset.single_le_sum (f := fun i => ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      e J) (fun i _ => Finset.sum_nonneg fun J _ => he J) hmem
    have pt : ∀ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Pm J ≤ e J + g J + Gm J := by
      intro J hJ
      have hc := (Finset.mem_powersetCard.mp hJ).2
      by_cases hS : J ⊆ S
      · have a := herr J hS hc.le
        have b := htop J hc hS
        have := abs_le.mp a; have := abs_le.mp b
        linarith
      · have : Pm J = 0 := by simp only [Pm, maskMass, if_neg hS]
        have : Gm J = 0 := by simp only [Gm, maskMass, if_neg hS]
        linarith [he J, hg J]
    calc ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Pm J
        ≤ ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), (e J + g J + Gm J) :=
          Finset.sum_le_sum pt
      _ = (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), e J) +
          (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), g J) +
          ∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), Gm J := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  refine base.trans ?_
  show (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, |Pm J - F J|) +
    levelF Pm (k + 1) + levelF Gm (k + 1) ≤ _
  linarith

/-- The lift-only error of an intersection. -/
def liftOnly (S : Finset (Fin p)) (Elift : Finset (Fin p) → ℝ) (J : Finset (Fin p)) : ℝ :=
  if J ⊆ S then |Elift J| else 0

/-- The total sieve error with the strip moved to the maximum level. -/
def exactErr2 (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (k : ℕ) (A' : Matrix (Fin p) (Fin p) ℝ) (Elift : Finset (Fin p) → ℝ) : ℝ :=
  stripMax ν y s S +
  (2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, liftOnly S Elift J) +
    (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), if J ⊆ S then |edgeCJd ν d y s J| else 0) +
    2 * levelF (fun J => maskMass (standardArray p) S (correlatedObservation A') J s) (k + 1))

theorem topS_le {p : ℕ} (S : Finset (Fin p)) (x : Finset (Fin p) → ℝ) (m : ℕ) :
    (∑ J ∈ (univ : Finset (Fin p)).powersetCard m, if J ⊆ S then |x J| else 0) ≤
      ∑ J ∈ (univ : Finset (Fin p)).powersetCard m, |x J| :=
  Finset.sum_le_sum fun J _ => by split_ifs <;> simp

/-- **Retained fitted CDF against the order-`d` baseline, strip at the maximum level.** -/
theorem retained_exact_d2 (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (k : ℕ) (A' : Matrix (Fin p) (Fin p) ℝ) (Elift : Finset (Fin p) → ℝ)
    (c : ℝ) (hS : S = keepColumns c y) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J) :
    |retainedFitCDF ν c y s -
        maskCDF (standardArray p) (keepColumns c y) (correlatedObservation A') s -
        corrSum (keepColumns c y) (edgeCJd ν d y s) k| ≤ exactErr2 ν d y s S k A' Elift := by
  classical
  set CE := edgeCJd ν d y s
  set eE := liftOnly S Elift
  unfold exactErr2
  rw [← hS]
  set F : Finset (Fin p) → ℝ := fun J => if J ⊆ S then edgeWd ν d y s J else 0
  set M := fun J => maskMass (standardArray p) S (correlatedObservation A') J s
  have hdec : ∀ J, J ⊆ S → J.card ≤ k + 1 → F J - M J - CE J = 0 := fun J hJ _ => by
    simp only [F, M, hJ, if_true]
    rw [mask_gauss_enum A' S J hJ s, edgeWd, edgeρd_split,
      exact_weight ν A' (enumJ J) _ _ hσ (fun j l => (hA' _ _).trans (liftCov_enum ν y s _ j l).symm)
        (fun l => hdiag _) s]
    simp only [CE, edgeCJd, edgeCJ, highCJ]; ring
  have herr : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (sample ν n) S (liftInd y s) J s - F J| ≤ eE J := fun J hJ hc => by
    simp only [F, eE, liftOnly, hJ, if_true]
    rw [lift_orthant_eq_mask ν y s S J hJ]
    exact (hlift J hJ hc).trans (le_abs_self _)
  have htop : ∀ J, J.card = k + 1 → J ⊆ S → |F J - M J| ≤ (if J ⊆ S then |CE J| else 0) :=
      fun J hc hJ => by
    rw [if_pos hJ, show F J - M J = CE J by linarith [hdec J hJ hc.le]]
  have he : ∀ J, 0 ≤ eE J := fun J => by
    simp only [eE, liftOnly]; split_ifs <;> positivity
  have hF0 : ∀ J, ¬ J ⊆ S → F J = 0 := fun J hJ => by simp [F, hJ]
  have key := mask_expansion_bound ν A' S (liftInd y s) (liftInd_measurable y s) s F eE
    (fun J => if J ⊆ S then |CE J| else 0) k hF0 herr htop he
    (fun J => by dsimp only; split_ifs <;> positivity)
  have hsum : ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (F J - M J) = corrSum S CE k := by
    unfold corrSum
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hc : J.card ≤ k + 1 := by
      rw [(Finset.mem_powersetCard.mp hJ).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : J ⊆ S
    · simp only [h, if_true]; linarith [hdec J h hc]
    · simp [F, M, maskMass, h]
  rw [hsum] at key
  have hfit := fit_vs_lift ν c y s hs hn hD
  rw [← hS] at hfit
  set R := retainedFitCDF ν c y s
  set ML := maskCDF (sample ν n) S (liftInd y s) s
  set MG := maskCDF (standardArray p) S (correlatedObservation A') s
  have e : R - MG - corrSum S CE k = (R - ML) + (ML - (MG + corrSum S CE k)) := by ring
  rw [e]
  exact (abs_add _ _).trans (add_le_add hfit key)

end Section811
end OrdinaryWildThreeHalves
