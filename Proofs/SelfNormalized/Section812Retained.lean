/-
  §8.12, the retained fitted CDF from per-intersection data (`JInput`): the actual columns, their
  lift, the lifted Edgeworth comparison and the base covariance factor, summed through the signed
  sieve (`retained_chain`). Output: `retainedFitCDF = maskCDF + corrSum + O(errors)`.
-/
import SelfNormalized.Section812Chain

open Real MeasureTheory ProbabilityTheory Set Finset
open SelfNormalized.GaussianOrthant (orthant)

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Per-intersection inputs at threshold `s` for the (re)sampled array `y`. -/
structure JInput (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p)
    (s : ℝ) (J : Finset (Fin p)) where
  Bm : Matrix (Fin J.card) (Fin J.card) ℝ
  Δ : Matrix (Fin J.card) (Fin J.card) ℝ
  lam : ℝ
  τ₀ : ℝ
  c : ℝ
  Elift : ℝ
  hl : 0 < lam
  hτ : 0 ≤ τ₀
  hc : 0 ≤ c
  hB : ∀ u : Fin J.card → ℝ, ∑ l, (∑ j, u j * Bm j l) ^ 2 =
    ∑ m, (∑ l, u l * A (enumJ J l) m) ^ 2 - (lam + τ₀) * ∑ j, u j ^ 2
  hΔ : ∀ j l, liftCov ν (liftA y (enumJ J)) (liftR y (enumJ J) s) j l -
    ∑ m, A (enumJ J j) m * A (enumJ J l) m = Δ j l
  hΔs : ∀ j l, Δ j l = Δ l j
  hpert : ∀ u, 0 ≤ τ₀ * ∑ j, u j ^ 2 + quadM Δ u
  hcb : ∀ u, τ₀ * ∑ j, u j ^ 2 + quadM Δ u ≤ c * ∑ j, u j ^ 2
  hdiag : ∀ l, ∑ m, A (enumJ J l) m ^ 2 ≠ 0
  hlift : |(sample ν n).real (liftVec (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹'
        orthant (fun _ => s)) -
      ∫ x in gaussVec ν (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹' orthant (fun _ => s),
        edgeρ ν x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
    Elift

variable (ν : ProbabilityMeasure ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p) (s : ℝ)
  (S : Finset (Fin p)) (k : ℕ)
  (dat : ∀ J : Finset (Fin p), J ⊆ S → J.card ≤ k + 1 → JInput ν A y s J)

/-- The lifted Edgeworth weight of an intersection. -/
def edgeW (J : Finset (Fin p)) : ℝ :=
  ∫ x in gaussVec ν (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹' orthant (fun _ => s),
    edgeρ ν x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The strip error of the column lift. -/
def stripE (J : Finset (Fin p)) : ℝ :=
  (sample ν n).real {w | ∃ j ∈ Finset.univ.image (enumJ J),
    |linStat y (natScale y) w j - s * (1 + quadDev y (natScale y) w j / 2)| ≤
      s * quadDev y (natScale y) w j ^ 2 / 2}

/-- Per-intersection correction, error and lift error (zero off the retained small sets). -/
def CJof (J : Finset (Fin p)) : ℝ :=
  if h : J ⊆ S ∧ J.card ≤ k + 1 then
    corrJ ν (liftA y (enumJ J)) (liftR y (enumJ J) s) (dat J h.1 h.2).lam (dat J h.1 h.2).Bm
      (dat J h.1 h.2).Δ s
  else 0

def rJof (J : Finset (Fin p)) : ℝ :=
  if h : J ⊆ S ∧ J.card ≤ k + 1 then
    (3 * J.card / √(dat J h.1 h.2).lam) ^ 4 *
      ((dat J h.1 h.2).τ₀ ^ 2 + ((dat J h.1 h.2).c * J.card) ^ 2) * (3 * (J.card : ℝ) ^ 4)
  else 0

def eJof (J : Finset (Fin p)) : ℝ :=
  if h : J ⊆ S ∧ J.card ≤ k + 1 then |stripE ν y s J| + |(dat J h.1 h.2).Elift| else 0

/-- **The retained fitted CDF from per-intersection data.** -/
theorem retained_chain (c : ℝ) (hS : S = keepColumns c y) (hkn : k + 1 ≤ n) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev y i j ^ 2) (hs : 0 ≤ s)
    (hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) :
    |retainedFitCDF ν c y s -
        maskCDF (standardArray p) (keepColumns c y) (correlatedObservation A) s -
        corrSum (keepColumns c y) (CJof ν A y s S k dat) k| ≤
      2 * (∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
          eJof ν A y s S k dat J) +
        (∑ J ∈ (univ : Finset (Fin p)).powersetCard (k + 1),
          (|CJof ν A y s S k dat J| + |rJof ν A y s S k dat J|)) +
        2 * levelF (fun J => maskMass (standardArray p) (keepColumns c y)
          (correlatedObservation A) J s) (k + 1) +
        decErr (keepColumns c y) (rJof ν A y s S k dat) k := by
  classical
  rw [← hS]
  set F : Finset (Fin p) → ℝ := fun J => if J ⊆ S then edgeW ν y s J else 0
  set M := fun J => maskMass (standardArray p) S (correlatedObservation A) J s
  have hdec : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |F J - M J - CJof ν A y s S k dat J| ≤ rJof ν A y s S k dat J := fun J hJ hc => by
    have hh : J ⊆ S ∧ J.card ≤ k + 1 := ⟨hJ, hc⟩
    simp only [F, M, CJof, rJof, hJ, hh, if_true, dif_pos]
    set d := dat J hJ hc
    exact mask_base_weight ν A S J hJ (hc.trans hkn) _ _ hσ d.Bm d.Δ d.hl d.hτ d.hc d.hB d.hΔ
      d.hΔs d.hpert d.hcb d.hdiag s
  have herr : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      |maskMass (sample ν n) S (fun w : Vec n => fun j => column (resample y w) j) J s - F J| ≤
        eJof ν A y s S k dat J := fun J hJ hc => by
    have hh : J ⊆ S ∧ J.card ≤ k + 1 := ⟨hJ, hc⟩
    simp only [F, eJof, hJ, hh, if_true, dif_pos]
    refine (column_edge ν y S J hJ hn hD hs (dat J hJ hc).hlift).trans ?_
    exact add_le_add (le_abs_self _) (le_abs_self _)
  have htop : ∀ J, J.card = k + 1 → J ⊆ S →
      |F J - M J| ≤ |CJof ν A y s S k dat J| + |rJof ν A y s S k dat J| := fun J hc hJ => by
    have := hdec J hJ hc.le
    calc |F J - M J| = |(F J - M J - CJof ν A y s S k dat J) + CJof ν A y s S k dat J| := by
          ring_nf
      _ ≤ |F J - M J - CJof ν A y s S k dat J| + |CJof ν A y s S k dat J| := abs_add _ _
      _ ≤ _ := by linarith [le_abs_self (rJof ν A y s S k dat J)]
  have he : ∀ J, 0 ≤ eJof ν A y s S k dat J := fun J => by
    unfold eJof; split_ifs <;> positivity
  have hF0 : ∀ J, ¬ J ⊆ S → F J = 0 := fun J hJ => by simp [F, hJ]
  have key := retained_first_order ν A c s y F (eJof ν A y s S k dat)
    (fun J => |CJof ν A y s S k dat J| + |rJof ν A y s S k dat J|) (CJof ν A y s S k dat)
    (rJof ν A y s S k dat) k (by rw [← hS]; exact hF0) (by rw [← hS]; exact herr)
    (by rw [← hS]; exact htop) (by rw [← hS]; exact hdec) he (fun J => by positivity)
  rw [← hS] at key
  exact key

end Section811
end OrdinaryWildThreeHalves
