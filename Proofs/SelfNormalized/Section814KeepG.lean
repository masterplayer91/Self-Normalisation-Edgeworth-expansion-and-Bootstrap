/-
  Generic kept set for the inner chain: copies of the retained/inner expansion lemmas with the
  kept-column rule `keepColumns c` replaced by an arbitrary column selector `c : Rows → Finset`.
  Needed to remove, from the inner sieve, kept bootstrap columns whose data column had a large
  entry (they are charged as deletions instead). `retainedG` is the retained fitted CDF for a
  general selector; `retainedFit_vs_G` bridges it to Debraj's `retainedFitCDF`.
-/
import SelfNormalized.Section814Omit6

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p m : ℕ}

/-- Retained fitted CDF for a general column selector. -/
def retainedG (ν : ProbabilityMeasure ℝ) (c : Rows n p → Finset (Fin p)) (y : Rows n p) (t : ℝ) : ℝ :=
  (sample ν n).real {w | ∀ j ∈ c y, column (resample y w) j ≤ t}

/-- The full first-order correction at threshold `s`: covariance term plus cubic terms. -/
def innerCG (ν : ProbabilityMeasure ℝ) (y : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (lam : ℝ) (k : ℕ)
    (B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (s : ℝ) : ℝ :=
  (∑ j, ∑ l, Δ s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
    corrSum (c y) (edgeCJ ν y s) k

/-- The width of the inner linearization. -/
def innerLinWG (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (t : ℝ) (k : ℕ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE g : ℝ) (w : Vec n) : ℝ :=
  (covLin ν x t H κX κY w + edgeTail ν (resample x w) t (c (resample x w)) k +
    |edgeFull ν (resample x w) t (c (resample x w)) - κE|) / g

/-- **(W3): linearization of the inner correction.** -/
theorem inner_linG (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (lam t : ℝ) (k : ℕ)
    (B₀ R κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE g : ℝ) (hg : 0 < g) (w : Vec n)
    (hΔ : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - R j l)
    (hn : 0 < n) (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2) :
    |innerCG ν (resample x w) c lam k B₀ Δ t / g -
        (linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) w)| ≤
      innerLinWG ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g w := by
  set H := hessE lam (-(t • ones (m + 1))) B₀
  set S := c (resample x w)
  have hcov := w3_cov ν x t R H κX κY w hn hQ he
  have hedge := corrSum_edge ν (resample x w) t S k
  have hC : innerCG ν (resample x w) c lam k B₀ Δ t =
      covPart ν x t R H w + corrSum S (edgeCJ ν (resample x w) t) k := by
    unfold innerCG covPart
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hΔ]; ring
  have hL : liftSum 0 (linBeta x H g) w = (∑ i, w3Beta x H i * (w i ^ 2 - 1)) / g := by
    unfold liftSum linBeta
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, zero_mul, zero_add]; ring
  rw [hC, hL, linH0, innerLinWG, ← add_div, ← sub_div, abs_div, abs_of_pos hg]
  refine div_le_div_of_nonneg_right ?_ hg.le
  calc |covPart ν x t R H w + corrSum S (edgeCJ ν (resample x w) t) k -
        (w3H0 ν x R H κX κY + κE + ∑ i, w3Beta x H i * (w i ^ 2 - 1))|
      = |(covPart ν x t R H w - (w3H0 ν x R H κX κY + ∑ i, w3Beta x H i * (w i ^ 2 - 1))) +
          (corrSum S (edgeCJ ν (resample x w) t) k - edgeFull ν (resample x w) t S) +
          (edgeFull ν (resample x w) t S - κE)| := by ring_nf
    _ ≤ _ := by
      refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add hcov hedge)) le_rfl)

/-- The full order-`d` correction at threshold `s`: covariance term, cubic and higher terms. -/
def innerCdG (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (lam : ℝ) (k : ℕ)
    (B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (s : ℝ) : ℝ :=
  (∑ j, ∑ l, Δ s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
    corrSum (c y) (edgeCJd ν d y s) k

/-- **Fitted CDF against the lifted CDF**: one strip per retained coordinate. -/
theorem fit_vs_liftG (ν : ProbabilityMeasure ℝ) (c : Rows n p → Finset (Fin p)) (y : Rows n p) (s : ℝ) (hs : 0 ≤ s)
    (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) :
    |retainedG ν c y s - maskCDF (sample ν n) (c y) (liftInd y s) s| ≤
      stripMax ν y s (c y) := by
  classical
  set S := c y
  set μ := sample ν n
  set A := {w : Vec n | ∀ j ∈ S, column (resample y w) j ≤ s}
  set B := {w : Vec n | ∀ j ∈ S, liftInd y s w j ≤ s}
  set U := ⋃ j ∈ S, stripSet y s j
  have eA : retainedG ν c y s = μ.real A := by
    rfl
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

/-- **Retained fitted CDF against the order-`d` baseline, strip at the maximum level.** -/
theorem retained_exact_d2G (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (k : ℕ) (A' : Matrix (Fin p) (Fin p) ℝ) (Elift : Finset (Fin p) → ℝ)
    (c : Rows n p → Finset (Fin p)) (hS : S = c y) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J) :
    |retainedG ν c y s -
        maskCDF (standardArray p) (c y) (correlatedObservation A') s -
        corrSum (c y) (edgeCJd ν d y s) k| ≤ exactErr2 ν d y s S k A' Elift := by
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
  have hfit := fit_vs_liftG ν c y s hs hn hD
  rw [← hS] at hfit
  set R := retainedG ν c y s
  set ML := maskCDF (sample ν n) S (liftInd y s) s
  set MG := maskCDF (standardArray p) S (correlatedObservation A') s
  have e : R - MG - corrSum S CE k = (R - ML) + (ML - (MG + corrSum S CE k)) := by ring
  rw [e]
  exact (abs_add _ _).trans (add_le_add hfit key)

/-- The width of the order-`d` inner linearization. -/
def innerLinWdG (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (t : ℝ) (k : ℕ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) (w : Vec n) : ℝ :=
  innerLinWG ν x c t k H κX κY κE g w +
    |corrSum (c (resample x w)) (highCJ ν d (resample x w) t) k - κH| / g

/-- **(W3), order `d`: linearization of the inner correction.** -/
theorem inner_lin_dG (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (lam t : ℝ) (k : ℕ)
    (B₀ R κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) (hg : 0 < g) (w : Vec n)
    (hΔ : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - R j l)
    (hn : 0 < n) (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2) :
    |innerCdG ν d (resample x w) c lam k B₀ Δ t / g -
        (linH0d ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH g +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) w)| ≤
      innerLinWdG ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH g w := by
  have h1 := inner_linG ν x c lam t k B₀ R κX κY Δ κE g hg w hΔ hn hQ he
  set S := c (resample x w)
  set Hs := corrSum S (highCJ ν d (resample x w) t) k
  have hsplit : innerCdG ν d (resample x w) c lam k B₀ Δ t =
      innerCG ν (resample x w) c lam k B₀ Δ t + Hs := by
    unfold innerCdG innerCG edgeCJd
    rw [corrSum_add]; ring
  have hH : linH0d ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH g =
      linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g + κH / g := by
    unfold linH0d linH0; ring
  rw [hsplit, hH, innerLinWdG]
  have e : (innerCG ν (resample x w) c lam k B₀ Δ t + Hs) / g -
      (linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g + κH / g +
        liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) w) =
      (innerCG ν (resample x w) c lam k B₀ Δ t / g -
        (linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) w)) + (Hs - κH) / g := by
    field_simp; ring
  rw [e]
  refine (abs_add _ _).trans (add_le_add h1 ?_)
  rw [abs_div, abs_of_pos hg]

/-- Extra error of the blockwise comparison: top-level block terms, per-block second-order
remainders, and the gap between the full covariance term `Hv` and its sieve over small blocks. -/
def blkX {p : ℕ} (S : Finset (Fin p)) (k : ℕ) (HJ Q : Finset (Fin p) → ℝ) (Hv : ℝ) : ℝ :=
  (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), if J ⊆ S then |HJ J| + Q J else 0) +
    decErr S Q k + |Hv - corrSum S HJ k|

theorem corrSum_addG {p : ℕ} (S : Finset (Fin p)) (C D : Finset (Fin p) → ℝ) (k : ℕ) :
    corrSum S (fun J => C J + D J) k = corrSum S C k + corrSum S D k := by
  unfold corrSum
  rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun J _ => ?_
  split_ifs <;> simp

/-- **Retained fitted CDF against the population Gaussian, blockwise** (as in Thm 4.1: the
sample lift covariance only enters through the `|J| × |J|` blocks, via `hQJ`). -/
theorem retained_exact_blockG (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (k : ℕ) (A A' : Matrix (Fin p) (Fin p) ℝ) (Elift HJ Q : Finset (Fin p) → ℝ)
    (c : Rows n p → Finset (Fin p)) (hS : S = c y) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J)
    (hQJ : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (standardArray p) S (correlatedObservation A') J s -
        maskMass (standardArray p) S (correlatedObservation A) J s - HJ J| ≤ Q J)
    (hQ0 : ∀ J, 0 ≤ Q J) :
    |retainedG ν c y s -
        maskCDF (standardArray p) (c y) (correlatedObservation A) s -
        corrSum (c y) (fun J => edgeCJd ν d y s J + HJ J) k| ≤
      exactErr2 ν d y s S k A Elift +
        ((∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), if J ⊆ S then |HJ J| + Q J else 0) +
          decErr S Q k) := by
  classical
  set CE := edgeCJd ν d y s
  set eE := liftOnly S Elift
  unfold exactErr2
  rw [← hS]
  set F : Finset (Fin p) → ℝ := fun J => if J ⊆ S then edgeWd ν d y s J else 0
  set M' := fun J => maskMass (standardArray p) S (correlatedObservation A') J s
  set M := fun J => maskMass (standardArray p) S (correlatedObservation A) J s
  have hdec : ∀ J, J ⊆ S → J.card ≤ k + 1 → F J - M' J - CE J = 0 := fun J hJ _ => by
    simp only [F, M', hJ, if_true]
    rw [mask_gauss_enum A' S J hJ s, edgeWd, edgeρd_split,
      exact_weight ν A' (enumJ J) _ _ hσ (fun j l => (hA' _ _).trans (liftCov_enum ν y s _ j l).symm)
        (fun l => hdiag _) s]
    simp only [CE, edgeCJd, edgeCJ, highCJ]; ring
  have hdec2 : ∀ J, J ⊆ S → J.card ≤ k + 1 → |F J - M J - (CE J + HJ J)| ≤ Q J := fun J hJ hc => by
    have h0 := hdec J hJ hc
    have := hQJ J hJ hc
    rw [show F J - M J - (CE J + HJ J) = M' J - M J - HJ J by linarith]; exact this
  have herr : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (sample ν n) S (liftInd y s) J s - F J| ≤ eE J := fun J hJ hc => by
    simp only [F, eE, liftOnly, hJ, if_true]
    rw [lift_orthant_eq_mask ν y s S J hJ]
    exact (hlift J hJ hc).trans (le_abs_self _)
  have htop : ∀ J, J.card = k + 1 → J ⊆ S →
      |F J - M J| ≤ (if J ⊆ S then |CE J| + (|HJ J| + Q J) else 0) := fun J hc hJ => by
    rw [if_pos hJ]
    have := hdec2 J hJ hc.le
    calc |F J - M J| = |(F J - M J - (CE J + HJ J)) + CE J + HJ J| := by ring_nf
      _ ≤ |F J - M J - (CE J + HJ J)| + |CE J| + |HJ J| := by
          refine (abs_add _ _).trans ?_; exact add_le_add_right (abs_add _ _) _
      _ ≤ _ := by linarith
  have he : ∀ J, 0 ≤ eE J := fun J => by
    simp only [eE, liftOnly]; split_ifs <;> positivity
  have hF0 : ∀ J, ¬ J ⊆ S → F J = 0 := fun J hJ => by simp [F, hJ]
  have key := mask_expansion_bound ν A S (liftInd y s) (liftInd_measurable y s) s F eE
    (fun J => if J ⊆ S then |CE J| + (|HJ J| + Q J) else 0) k hF0 herr htop he
    (fun J => by have := hQ0 J; dsimp only; split_ifs <;> positivity)
  have hsplit : (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
      (if J ⊆ S then |CE J| + (|HJ J| + Q J) else 0)) =
      (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), if J ⊆ S then |CE J| else 0) +
      (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1), if J ⊆ S then |HJ J| + Q J else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun J _ => ?_; split_ifs <;> ring
  have hsum : |(∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (F J - M J)) - corrSum S (fun J => CE J + HJ J) k| ≤ decErr S Q k := by
    unfold corrSum decErr
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => ?_)
    have hc : J.card ≤ k + 1 := by
      rw [(Finset.mem_powersetCard.mp hJ).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : J ⊆ S
    · simp only [h, if_true]; exact hdec2 J h hc
    · simp [F, M, maskMass, h]
  have hfit := fit_vs_liftG ν c y s hs hn hD
  rw [← hS] at hfit
  rw [hsplit] at key
  set R := retainedG ν c y s
  set ML := maskCDF (sample ν n) S (liftInd y s) s
  set MG := maskCDF (standardArray p) S (correlatedObservation A) s
  set Sg := ∑ i ∈ range (k + 2), (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      (F J - M J)
  have e : R - MG - corrSum S (fun J => CE J + HJ J) k =
      (R - ML) + (ML - (MG + Sg)) + (Sg - corrSum S (fun J => CE J + HJ J) k) := by ring
  rw [e]
  refine (abs_add _ _).trans ?_
  refine (add_le_add_right (abs_add _ _) _).trans ?_
  linarith

/-- **Retained fitted CDF against the full population Gaussian** (blockwise; replaces the
full-dimensional interpolation, which needs a nonsingular sample lift covariance). -/
theorem retained_full_d2G {m : ℕ} (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (m + 1)) (s : ℝ)
    (S : Finset (Fin (m + 1))) (k : ℕ) (A A' B₀ Δ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam : ℝ} (Elift HJ Q : Finset (Fin (m + 1)) → ℝ)
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (hS : S = c y) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J)
    (hQJ : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (standardArray (m + 1)) S (correlatedObservation A') J s -
        maskMass (standardArray (m + 1)) S (correlatedObservation A) J s - HJ J| ≤ Q J)
    (hQ0 : ∀ J, 0 ≤ Q J) :
    |retainedG ν c y s - gaussianMaxCDF A s -
        ((∑ j, ∑ l, Δ j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
          corrSum (c y) (edgeCJd ν d y s) k)| ≤
      exactErr2 ν d y s S k A Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ c y),
          (standardArray (m + 1)).real {g | s < correlatedObservation A g j}) +
        blkX S k HJ Q ((∑ j, ∑ l, Δ j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2) := by
  have h1 := retained_exact_blockG ν d y s S k A A' Elift HJ Q c hS hn hD hs hσ hA' hdiag hlift hQJ hQ0
  have h2 := mask_gap A (c y) s
  rw [corrSum_addG] at h1
  unfold blkX
  rw [← hS] at h1 h2 ⊢
  set R := retainedG ν c y s
  set Mk := maskCDF (standardArray (m + 1)) S (correlatedObservation A) s
  set G := gaussianMaxCDF A s
  set H := (∑ j, ∑ l, Δ j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2
  set Cs := corrSum S (edgeCJd ν d y s) k
  set Ch := corrSum S HJ k
  have e : R - G - (H + Cs) = (R - Mk - (Cs + Ch)) + (Mk - G) - (H - Ch) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have := (abs_add _ _).trans (add_le_add h1 h2)
  linarith

/-- **Inner comparison at full dimension, order-`d` baseline.** -/
theorem inner_shifted_d2G (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (m + 1)) (s t : ℝ)
    (S : Finset (Fin (m + 1))) (k : ℕ) (A A' B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam L K R : ℝ} (hl : 0 < lam) (hK : 0 ≤ K) (Elift : Finset (Fin (m + 1)) → ℝ)
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (hS : S = c y) (hn : 0 < n)
    (hDv : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
          orthant (fun _ => s)) - edgeWd ν d y s J| ≤ Elift J)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (HJ Q : Finset (Fin (m + 1)) → ℝ)
    (hQJ : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (standardArray (m + 1)) S (correlatedObservation A') J s -
        maskMass (standardArray (m + 1)) S (correlatedObservation A) J s - HJ J| ≤ Q J)
    (hQ0 : ∀ J, 0 ≤ Q J)
    (hD : DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hR : |s - t| + |innerCdG ν d y c lam k B₀ Δ t| / gt lam B₀ t ≤ R)
    (hC : |innerCdG ν d y c lam k B₀ Δ s - innerCdG ν d y c lam k B₀ Δ t| ≤ L * |s - t|) :
    |retainedG ν c y s -
        gaussianMaxCDF A (s + innerCdG ν d y c lam k B₀ Δ t / gt lam B₀ t)| ≤
      (exactErr2 ν d y s S k A Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ c y),
          (standardArray (m + 1)).real {g | s < correlatedObservation A g j}) +
        blkX S k HJ Q ((∑ j, ∑ l, Δ s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2)) +
      L * |s - t| +
      K * (|s - t| + |innerCdG ν d y c lam k B₀ Δ t| / gt lam B₀ t) *
        (|innerCdG ν d y c lam k B₀ Δ t| / gt lam B₀ t) :=
  shift_of_expansion A B₀ hl hcov₀ hK hD (innerCdG ν d y c lam k B₀ Δ) hf s _ hR
    (retained_full_d2G ν d y s S k A A' B₀ (Δ s) Elift HJ Q c hS hn hDv hs hσ hA' hdiag hlift
      hQJ hQ0) hC

/-- **Retained fitted CDF at the linearized shift.** Chains `inner_shifted` (at the resampled
rows), `inner_linG` and `retained_of_inner`: the retained fitted CDF at `s` is the base Gaussian
max CDF at `s + h(w)`, `h(w) = h₀ + liftSum 0 β w`, up to the inner error plus
`(g + K R) · innerLinWG`. -/
theorem retained_lin_d2G (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (w : Vec n) (s t : ℝ)
    (k : ℕ) (A A' B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {lam L K R : ℝ} (hl : 0 < lam) (hK : 0 ≤ K) (Elift : Finset (Fin (m + 1)) → ℝ)
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (κE κH : ℝ) (hn : 0 < n)
    (hDv : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    (hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν (resample x w) s j l)
    (hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0)
    (hlift : ∀ J, J ⊆ c (resample x w) → J.card ≤ k + 1 →
      |(sample ν n).real (liftVec (liftA (resample x w) (enumJ J))
          (liftR (resample x w) (enumJ J) s) ⁻¹' SelfNormalized.GaussianOrthant.orthant
            (fun _ => s)) - edgeWd ν d (resample x w) s J| ≤ Elift J)
    (hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2)
    (HJ Q : Finset (Fin (m + 1)) → ℝ)
    (hQJ : ∀ J, J ⊆ c (resample x w) → J.card ≤ k + 1 →
      |maskMass (standardArray (m + 1)) (c (resample x w)) (correlatedObservation A') J s -
        maskMass (standardArray (m + 1)) (c (resample x w)) (correlatedObservation A) J s - HJ J| ≤ Q J)
    (hQ0 : ∀ J, 0 ≤ Q J)
    (hΔt : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - ∑ a, A j a * A l a)
    (hD : DensityLip lam B₀ t K R) (hf : 0 < gt lam B₀ t)
    (hR : |s - t| + |innerCdG ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t ≤ R)
    (hC : |innerCdG ν d (resample x w) c lam k B₀ Δ s - innerCdG ν d (resample x w) c lam k B₀ Δ t| ≤
      L * |s - t|)
    (hQ : ∀ j, 0 < Q0 x j j) (he : ∀ j, |eW x w j j| ≤ 1 / 2)
    (h1 : |s + innerCdG ν d (resample x w) c lam k B₀ Δ t / gt lam B₀ t - t| ≤ R)
    (h2 : |s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
        liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) - t| ≤ R) :
    |retainedG ν c (resample x w) s -
        gaussianMaxCDF A (s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w))| ≤
      ((exactErr2 ν d (resample x w) s (c (resample x w)) k A Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A g j}) +
        blkX (c (resample x w)) k HJ Q
          ((∑ j, ∑ l, Δ s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2)) +
      L * |s - t| +
      K * (|s - t| + |innerCdG ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t) *
        (|innerCdG ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t)) +
      (|gt lam B₀ t| + K * R) * innerLinWdG ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
        (gt lam B₀ t) w := by
  have hin := inner_shifted_d2G ν d (resample x w) s t (c (resample x w)) k A A' B₀ Δ
    hl hK Elift c rfl hn hDv hs hσ hA' hdiag hlift hcov₀ HJ Q hQJ hQ0 hD hf hR hC
  have hlin := inner_lin_dG ν d x c lam t k B₀ (fun j l => ∑ a, A j a * A l a) κX κY Δ κE κH
    (gt lam B₀ t) hf w hΔt hn hQ he
  exact retained_of_inner A B₀ hl hcov₀ hK hD hin hlin h1 h2

/-- **Width of the order-`d` inner linearization** in full-dimension terms. -/
theorem innerLinWd_leG (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (t : ℝ) (k : ℕ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) (hg : 0 < g) (w : Vec n) :
    innerLinWdG ν d x c t k H κX κY κE κH g w ≤
      innerLinWG ν x c t k H κX κY κE g w +
        (|highFull ν d (resample x w) t (c (resample x w)) - κH| +
          highTail ν d (resample x w) t (c (resample x w)) k) / g := by
  unfold innerLinWdG
  refine add_le_add_left (div_le_div_of_nonneg_right ?_ hg.le) _
  have h := corrSum_high ν d (resample x w) t (c (resample x w)) k
  calc _ = |(corrSum (c (resample x w)) (highCJ ν d (resample x w) t) k -
          highFull ν d (resample x w) t (c (resample x w))) +
        (highFull ν d (resample x w) t (c (resample x w)) - κH)| := by ring_nf
    _ ≤ _ := by
      refine (abs_add _ _).trans ?_
      linarith

/-- Hypotheses of `retained_lin_d2G` at one `(w, s)`. -/
structure RetainedLinHypG (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (w : Vec n)
    (s t : ℝ) (k : ℕ) (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : ℝ) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (κE κH : ℝ) where
  A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  Δ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  HJ : Finset (Fin (m + 1)) → ℝ
  Q : Finset (Fin (m + 1)) → ℝ
  L : ℝ
  K : ℝ
  R : ℝ
  Elift : Finset (Fin (m + 1)) → ℝ
  hl : 0 < lam
  hK : 0 ≤ K
  hn : 0 < n
  hDv : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2
  hs : 0 ≤ s
  hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2
  hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν (resample x w) s j l
  hdiag : ∀ l, ∑ m, A' l m ^ 2 ≠ 0
  hlift : ∀ J, J ⊆ c (resample x w) → J.card ≤ k + 1 → |(sample ν n).real (liftVec (liftA (resample x w) (enumJ J)) (liftR (resample x w) (enumJ J) s) ⁻¹' SelfNormalized.GaussianOrthant.orthant (fun _ => s)) - edgeWd ν d (resample x w) s J| ≤ Elift J
  hcov₀ : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 = ∑ l, (∑ j, r j * B₀ j l) ^ 2 + lam * ∑ j, r j ^ 2
  hQJ : ∀ J, J ⊆ c (resample x w) → J.card ≤ k + 1 →
    |maskMass (standardArray (m + 1)) (c (resample x w)) (correlatedObservation A') J s -
      maskMass (standardArray (m + 1)) (c (resample x w)) (correlatedObservation A) J s - HJ J| ≤ Q J
  hQ0 : ∀ J, 0 ≤ Q J
  hΔs : ∀ j l, Δ s j l = liftCovG ν (resample x w) s j l - ∑ a, A j a * A l a
  hΔt : ∀ j l, Δ t j l = liftCovG ν (resample x w) t j l - ∑ a, A j a * A l a
  hD : DensityLip lam B₀ t K R
  hf : 0 < gt lam B₀ t
  hR : |s - t| + |innerCdG ν d (resample x w) c lam k B₀ Δ t| / gt lam B₀ t ≤ R
  hC : |innerCdG ν d (resample x w) c lam k B₀ Δ s - innerCdG ν d (resample x w) c lam k B₀ Δ t| ≤ L * |s - t|
  hQ : ∀ j, 0 < Q0 x j j
  he : ∀ j, |eW x w j j| ≤ 1 / 2
  h1 : |s + innerCdG ν d (resample x w) c lam k B₀ Δ t / gt lam B₀ t - t| ≤ R
  h2 : |s + (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) + liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) - t| ≤ R

/-- The blockwise comparison error of `RetainedLinHypG`. -/
def RetainedLinHypG.blk {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ} {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ}
    (H : RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH) : ℝ :=
  blkX (c (resample x w)) k H.HJ H.Q
    ((∑ j, ∑ l, H.Δ s j l * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2)

/-- The error of `retained_lin_d2G`. -/
def RetainedLinHypG.err {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ} {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ}
    (H : RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH) : ℝ :=
  ((exactErr2 ν d (resample x w) s (c (resample x w)) k A H.Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A g j}) + H.blk) +
      H.L * |s - t| +
      H.K * (|s - t| + |innerCdG ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t) *
        (|innerCdG ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t)) +
      (|gt lam B₀ t| + H.K * H.R) * innerLinWdG ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
        (gt lam B₀ t) w

theorem RetainedLinHypG.bound {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ} {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ}
    (H : RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH) :
    |retainedG ν c (resample x w) s -
        gaussianMaxCDF A (s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w))| ≤ H.err :=
  retained_lin_d2G ν d x w s t k A H.A' B₀ κX κY H.Δ H.hl H.hK H.Elift c κE κH H.hn H.hDv H.hs
    H.hσ H.hA' H.hdiag H.hlift H.hcov₀ H.HJ H.Q H.hQJ H.hQ0 H.hΔt H.hD H.hf H.hR H.hC H.hQ H.he H.h1 H.h2

/-- **Per-level error, strip once.** Like `RetainedLinHypG.err_le` but without re-counting the
per-intersection strips. -/
theorem RetainedLinHypG.err_le2 {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {w : Vec n}
    {s t : ℝ} {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ} {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ}
    (H : RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH) :
    H.err ≤
      ((stripMax ν (resample x w) s (c (resample x w)) +
          exactRest ν d (resample x w) s (c (resample x w)) k A H.Elift) +
        (∑ j ∈ univ.filter (fun j => j ∉ c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A g j}) + H.blk) +
      H.L * |s - t| +
      H.K * (|s - t| + |innerCdG ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t) *
        (|innerCdG ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t) +
      (|gt lam B₀ t| + H.K * H.R) *
        (innerLinWG ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) w +
          (|highFull ν d (resample x w) t (c (resample x w)) - κH| +
            highTail ν d (resample x w) t (c (resample x w)) k) / gt lam B₀ t) := by
  unfold RetainedLinHypG.err
  rw [exactErr2_eq_rest]
  have h2 := innerLinWd_leG ν d x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
    (gt lam B₀ t) H.hf w
  have hc : 0 ≤ |gt lam B₀ t| + H.K * H.R := by
    have hR : 0 ≤ H.R := (add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) H.hf.le)).trans H.hR
    have := H.hK; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  linarith

end Section811
end OrdinaryWildThreeHalves
