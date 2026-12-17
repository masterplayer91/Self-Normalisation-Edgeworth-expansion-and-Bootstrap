/-
  Tails of the Edgeworth corrections for the lifted Gaussian vector `fullV`:
  * `fullV_count_mgf`: the count generating function of `fullV` at threshold `s` (through a factor
    `A'` of the global lifted covariance);
  * `edgeTail_le`, `highTail_le`: the level-`(k+2)` Bonferroni tails of the cubic and the
    higher-order corrections;
  * `topCorr_le`: the top-level corrections `Σ_{|J| = k+1} |edgeCJd J|` of `exactErrD`.
  Each is `≤ (c ‖W‖₂² + c⁻¹ exp((((1+z)²)^{K/σ₀²} − 1) log(1/η))) / (2 zᵐ)` for every `c, z > 0`.
-/
import SelfNormalized.Section813FullCount

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- Hypotheses on a factor `A'` of the global lifted covariance used by the tail bounds. -/
structure LiftFactorHyp (ν : ProbabilityMeasure ℝ) (y : Rows n (p + 1)) (s : ℝ)
    (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (Kq σ0 η δ : ℝ) : Prop where
  hσ : 0 ≤ (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2
  hA' : ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l
  hσ0 : 0 < σ0
  hdiag : ∀ j, σ0 ^ 2 ≤ ∑ m, A' j m ^ 2
  hspec : ∀ u : Fin (p + 1) → ℝ, ∑ l, (∑ j, u j * A' j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2
  hK : 0 < Kq
  hη : 0 < η
  hδ : 0 < δ
  central : η ≤ (stdPi (Fin (p + 1))).real {g | ∀ j, subObs A' id g j ≤ s - δ}

theorem fullV_count_mgf (ν : ProbabilityMeasure ℝ) (y : Rows n (p + 1)) (s : ℝ)
    (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {Kq σ0 η δ z : ℝ}
    (H : LiftFactorHyp ν y s A' Kq σ0 η δ) (zp : 0 ≤ z) (S : Finset (Fin (p + 1))) :
    ∫ x, (1 + z) ^ exCount (fullV ν y s) s S x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      exp (((1 + z) ^ (Kq / σ0 ^ 2) - 1) * (-log η)) := by
  have hcov : ∀ r : Fin (p + 1) → ℝ, ∑ m, (∑ l, r l * A' (id l) m) ^ 2 =
      ∑ i, ((∑ j, r j * (liftA y id j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * liftR y id s j i)) ^ 2 +
        (∑ j, r j * (Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
          (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * liftR y id s j i)) ^ 2) := fun r => by
    rw [quad_rows, ← qf_liftCov_rows ν (liftA y id) (liftR y id s) H.hσ r]
    simp only [qf, id]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [H.hA']; rfl
  have hV : fullV ν y s = rowVec
      (fun i j => liftA y id j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * liftR y id s j i)
      (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * liftR y id s j i) := by
    funext x; exact gaussVec_eq_rowVec ν _ _ x
  rw [hV]
  exact rowVec_count_mgf A' _ _ hcov H.hσ0 H.hdiag H.hspec H.hK zp H.hη H.hδ S H.central

theorem cubW_sq_integrable (ν : ProbabilityMeasure ℝ) :
    Integrable (fun x => cubW (n := n) ν x ^ 2)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h := (edgeρ_memLp (ν := ν) (n := n)).sub (memLp_const (1 : ℝ))
  refine (h.integrable_sq).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [edgeρ, cubW]

theorem highW_sq_integrable (ν : ProbabilityMeasure ℝ) (d : ℕ) :
    Integrable (fun x => highW (n := n) ν d x ^ 2)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ((edgeρd_memLp (ν := ν) d).sub edgeρ_memLp).integrable_sq

/-- The generic tail bound at `fullV`. -/
theorem fullV_tail {W : (Fin n → ℝ × ℝ) → ℝ}
    (hW : Integrable W (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)))
    (hW2 : Integrable (fun x => W x ^ 2)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)))
    (ν : ProbabilityMeasure ℝ) (y : Rows n (p + 1)) (s : ℝ)
    (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {Kq σ0 η δ z c : ℝ}
    (H : LiftFactorHyp ν y s A' Kq σ0 η δ) (hz : 0 < z) (hc : 0 < c)
    (S : Finset (Fin (p + 1))) (m : ℕ) :
    ∑ J ∈ S.powersetCard m, ∫ x, |W x| * exInd (fullV ν y s) s J x
        ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      (c * ∫ x, W x ^ 2 ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * exp ((((1 + z) ^ 2) ^ (Kq / σ0 ^ 2) - 1) * (-log η))) / (2 * z ^ m) := by
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)) := inferInstance
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
      (gaussianReal 0 1).prod (gaussianReal 0 1)) := Measure.pi.instIsProbabilityMeasure _
  have h := tail_amgm _ hW hW2 (gaussVec_measurable ν (liftA y id) (liftR y id s)) s S m hz hc
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)) _
  have := fullV_count_mgf ν y s A' H (z := (1 + z) ^ 2 - 1) (by nlinarith) S
  simp only [add_sub_cancel] at this
  exact this

theorem edgeTail_le (ν : ProbabilityMeasure ℝ) (y : Rows n (p + 1)) (s : ℝ)
    (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {Kq σ0 η δ z c : ℝ}
    (H : LiftFactorHyp ν y s A' Kq σ0 η δ) (hz : 0 < z) (hc : 0 < c)
    (S : Finset (Fin (p + 1))) (k : ℕ) :
    edgeTail ν y s S k ≤
      (c * ∫ x, cubW ν x ^ 2 ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * exp ((((1 + z) ^ 2) ^ (Kq / σ0 ^ 2) - 1) * (-log η))) / (2 * z ^ (k + 2)) :=
  fullV_tail (cubW_integrable ν) (cubW_sq_integrable ν) ν y s A' H hz hc S (k + 2)

theorem highTail_le (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (p + 1)) (s : ℝ)
    (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {Kq σ0 η δ z c : ℝ}
    (H : LiftFactorHyp ν y s A' Kq σ0 η δ) (hz : 0 < z) (hc : 0 < c)
    (S : Finset (Fin (p + 1))) (k : ℕ) :
    highTail ν d y s S k ≤
      (c * ∫ x, highW ν d x ^ 2 ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * exp ((((1 + z) ^ 2) ^ (Kq / σ0 ^ 2) - 1) * (-log η))) / (2 * z ^ (k + 2)) :=
  fullV_tail (highW_integrable ν d) (highW_sq_integrable ν d) ν y s A' H hz hc S (k + 2)

theorem edgeCJd_eq (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) :
    edgeCJd ν d y s J = ∫ x, (cubW ν x + highW ν d x) * exInd (fullV ν y s) s J x
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h1 : Integrable (fun x => cubW ν x * exInd (fullV ν y s) s J x)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have := (cubW_integrable (n := n) ν).bdd_mul' (c := 1)
      (exInd_measurable (gaussVec_measurable ν (liftA y id) (liftR y id s)) s J).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg _ s J x)]; exact exInd_le_one _ s J x)
    simpa [mul_comm] using this
  have h2 : Integrable (fun x => highW ν d x * exInd (fullV ν y s) s J x)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have := (highW_integrable (n := n) ν d).bdd_mul' (c := 1)
      (exInd_measurable (gaussVec_measurable ν (liftA y id) (liftR y id s)) s J).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg _ s J x)]; exact exInd_le_one _ s J x)
    simpa [mul_comm] using this
  unfold edgeCJd
  rw [edgeCJ_eq, highCJ_eq, ← integral_add h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring

/-- **Top-level corrections of `exactErrD`.** -/
theorem topCorr_le (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n (p + 1)) (s : ℝ)
    (A' : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) {Kq σ0 η δ z c : ℝ}
    (H : LiftFactorHyp ν y s A' Kq σ0 η δ) (hz : 0 < z) (hc : 0 < c) (k : ℕ) :
    ∑ J ∈ (univ : Finset (Fin (p + 1))).powersetCard (k + 1), |edgeCJd ν d y s J| ≤
      (c * ∫ x, (cubW ν x + highW ν d x) ^ 2
          ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) +
        c⁻¹ * exp ((((1 + z) ^ 2) ^ (Kq / σ0 ^ 2) - 1) * (-log η))) / (2 * z ^ (k + 1)) := by
  have hW := (cubW_integrable (n := n) ν).add (highW_integrable ν d)
  have hW2 : Integrable (fun x => (cubW ν x + highW ν d x) ^ 2)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hm : MemLp (fun x => cubW ν x + highW ν d x) 2
        (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      have h1 := (edgeρ_memLp (ν := ν) (n := n)).sub (memLp_const (1 : ℝ))
      have h2 := (edgeρd_memLp (ν := ν) (n := n) d).sub (edgeρ_memLp (ν := ν))
      refine (h1.add h2).congr_norm ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((cubW_integrable ν).add (highW_integrable ν d)).aestronglyMeasurable
      · simp [edgeρ, cubW, highW]
    exact hm.integrable_sq
  refine le_trans (Finset.sum_le_sum fun J _ => ?_)
    (fullV_tail hW hW2 ν y s A' H hz hc univ (k + 1))
  rw [edgeCJd_eq]
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [abs_mul, abs_of_nonneg (exInd_nonneg _ s J x)]; rfl

end Section811
end OrdinaryWildThreeHalves
