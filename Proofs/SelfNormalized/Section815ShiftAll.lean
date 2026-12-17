/-
  The inner shift `C t − h₀ g` at the parent: population centre plus fluctuation widths.
-/
import SelfNormalized.Section815ShiftCJ

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {n m : ℕ}

theorem shift_split_XY (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (t : ℝ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (β : Vec n) :
    (∑ j, ∑ l, H j l * ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) * (Section811.movedX x t β j l - κX j l) +
        ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (Section811.movedY x t β j l - κY j l))) / 2 =
      (∑ j, ∑ l, H j l * ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) * (Section811.movedX x t β j l - κX j l))) / 2 +
      (∑ j, ∑ l, H j l * (((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * (Section811.movedY x t β j l - κY j l))) / 2 := by
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **The inner shift at the parent.** -/
theorem shift_fluct (ν : ProbabilityMeasure ℝ) {Cb c₀ : ℝ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : Rows n (m + 1)) (hn : 0 < n) (lam t g : ℝ) (hg : g ≠ 0) (k : ℕ)
    (B₀ R' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Reg S T : Finset (Fin (m + 1))) (hST : S ⊆ T)
    (R : Fin (m + 1) → Fin (m + 1) → ℝ) (c3 : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ)
    {Tm T3m : ℝ} (hTm : 0 ≤ Tm) (hT3m : 0 ≤ T3m)
    (D3 : (J : Finset (Fin (m + 1))) → (Fin 3 → Fin J.card) → ℝ)
    (hcmp : ∀ J (a b : Fin n → Fin J.card → ℝ) (κ' : Fin 4 → ℝ),
      Section811.blockDev A J a b * Section811.logW (Section811.blockG A J t) ≤ c₀ →
      |Section811.edgeCorr a b κ' (fun _ => t) - Section811.cubLin a b κ' (D3 J)| ≤
        Cb ^ J.card * Section811.cubMass a b κ' * Section811.blockDev A J a b *
          Section811.logW (Section811.blockG A J t) ^ 2 *
          Real.sqrt (Section811.logW (Section811.blockG A J t)) * Section811.blockG A J t)
    (hsm : ∀ J, J ⊆ S → J.card ≤ k + 1 →
      Section811.blockDev A J
        (Section811.mvA ν x t (Section811.linBeta x (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) g) J)
        (Section811.mvB ν x t (Section811.linBeta x (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) g) J) *
        Section811.logW (Section811.blockG A J t) ≤ c₀)
    (hm3 : ∫ y, y ^ 3 ∂(ν : Measure ℝ) = 1) (hm4 : 0 ≤ ∫ w, w ^ 4 ∂(ν : Measure ℝ))
    (hi : ∀ i, Integrable (Section811.refRow ν t x D3 T k i) (ν : Measure ℝ))
    (h3 : Integrable (fun y : ℝ => y ^ 3) (ν : Measure ℝ))
    (h4 : Integrable (fun y : ℝ => y ^ 4) (ν : Measure ℝ))
    (h6 : Integrable (fun y : ℝ => y ^ 6) (ν : Measure ℝ))
    (htri : ∀ a b c : Fin (m + 1), |AvgW.T3 x a b c - c3 a b c / sqrt n| ≤
      (AvgW.triW a b c Tm n).eval c3 R x)
    (hrho : ∀ a b, |Section811.rho0 x a b - R a b| ≤ (AvgW.rhoW a b (R a b)).eval c3 R x)
    (hT3 : ∀ a b c, |AvgW.T3 x a a c| + |AvgW.T3 x b b c| ≤ T3m) :
    |Section811.movedC ν x lam k B₀ R'
        (Section811.linBeta x (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) g) S t -
      Section811.linH0 ν x R' (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀)
        (Section811.covKX ν x t Reg) (Section811.covKY ν x t Reg)
        (∑ i, ∫ y, Section811.refRow ν t x D3 T k i y ∂(ν : Measure ℝ)) g * g -
      shiftXpop c3 R g (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) n| ≤
      ((∑ j, ∑ l, if j ∈ Reg ∧ l ∈ Reg then 0 else
          |Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀ j l| * |t| / 2) +
        (shiftXW R g Tm T3m (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) n).eval c3 R x) +
      shiftYW (∫ w, w ^ 4 ∂(ν : Measure ℝ)) t g (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) x +
      (Section811.decErr S (Section811.mvRem ν Cb A x t
          (Section811.linBeta x (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) g)) k +
        Section811.decErr S (Section811.mvRefW ν t x
          (Section811.linBeta x (Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀) g) D3) k +
        Section811.delSieve S T (Section811.refCub ν t x D3 1) k +
        (2 + 2 * (|t * Section811.m3c ν| / 2 + |Section811.σc ν * t| / 2) ^ 2 +
          2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) +
          2 * (|t * Section811.m3c ν| / 2 + |Section811.σc ν * t| / 2) ^ 2 *
            (∫ y, y ^ 6 ∂(ν : Measure ℝ))) *
          ∑ i, Section811.decErr T (Section811.refRw ν t x D3 i) k) := by
  set H := Section811.hessE lam (-(t • Section811.ones (m + 1))) B₀
  set β := Section811.linBeta x H g
  rw [Section811.moved_shift_eq ν x lam t k B₀ R' _ _ S _ g hg, shift_split_XY, shiftX_eq ν hm3]
  have hX := shiftX_fluct hn x t g hg H Reg R c3 hTm hT3m htri hrho hT3
  have hY := shiftY_le ν x t g H Reg hm4
  have hC := Section811.shiftCJ_le ν A t D3 hcmp x β S T hST k hsm hm3 hi h3 h4 h6
  set a := shiftX x t g H Reg
  set b := (∑ j, ∑ l, H j l * (((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) *
      (Section811.movedY x t β j l - Section811.covKY ν x t Reg j l))) / 2
  set c := Section811.corrSum S (Section811.movedCJ ν x t 0 β) k -
    ∑ i, ∫ y, Section811.refRow ν t x D3 T k i y ∂(ν : Measure ℝ)
  have e : a + b + c - shiftXpop c3 R g H n = (a - shiftXpop c3 R g H n) + b + c := by ring
  rw [e]
  exact (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add hX hY)) hC)

end Section813
end OrdinaryWildThreeHalves
