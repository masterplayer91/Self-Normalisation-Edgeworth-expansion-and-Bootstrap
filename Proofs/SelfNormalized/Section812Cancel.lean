/-
  §8.12, the cancellation: bounds for the signed shift `c_x(b) = C''(t) - h₀ g(t)`.
  * `shift_of_phi`: if the shift is `Φ(t(b))` with `G(t(b)) = b`, `G` has slope at least `f₀` on
    the central interval and `Φ` is bounded by `M` and `LΦ`-Lipschitz there, then `|c(b)| ≤ M` and
    `c` is `LΦ/f₀`-Lipschitz in `b` (the `c_bdd`, `c_lip` inputs of `thm42_of_ingredients`).
  * `moved_shift_eq`: with the moved correction of the linearized shift (`α = 0`,
    `β = w3Beta/g`), the shift is, identically,
    `½ Σ H (μ₃ (movedX - κX) + (m₄-1)(movedY - κY)) + (corrSum movedCJ - κE)`:
    the correlation parts cancel exactly (`liftA_prod_rho0`), leaving the cubic/quartic lift
    terms of the moved rows against their resampling centres and the cubic Edgeworth term.
  * `moved_shift_le`: the cubic sieve is replaced by its full-dimension value up to the
    Bonferroni tail, giving an explicit bound `shiftBd`.
-/
import SelfNormalized.Section812W3Lin
import SelfNormalized.Section812MovedFull

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- Inverse of a function with slope at least `f₀` is `1/f₀`-Lipschitz. -/
theorem inv_lip {G : ℝ → ℝ} {I : Set ℝ} {f₀ : ℝ} (hf₀ : 0 < f₀)
    (hslope : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → f₀ * (t₂ - t₁) ≤ G t₂ - G t₁)
    {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) : |t - t'| ≤ |G t - G t'| / f₀ := by
  rw [le_div_iff₀ hf₀]
  rcases le_total t t' with h | h
  · have := hslope t ht t' ht' h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]; nlinarith
  · have := hslope t' ht' t ht h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]; nlinarith

/-- **Shift bounds from a threshold function.** -/
theorem shift_of_phi {G Φ : ℝ → ℝ} {I J : Set ℝ} {f₀ M LΦ : ℝ} (hf₀ : 0 < f₀) (hL : 0 ≤ LΦ)
    (hslope : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → f₀ * (t₂ - t₁) ≤ G t₂ - G t₁)
    (hΦ : ∀ t ∈ I, |Φ t| ≤ M) (hΦL : ∀ t ∈ I, ∀ t' ∈ I, |Φ t - Φ t'| ≤ LΦ * |t - t'|)
    (tq : ℝ → ℝ) (htq : ∀ b ∈ J, G (tq b) = b) (hti : ∀ b ∈ J, tq b ∈ I) :
    (∀ b ∈ J, |Φ (tq b)| ≤ M) ∧
      (∀ b ∈ J, ∀ b' ∈ J, |Φ (tq b) - Φ (tq b')| ≤ LΦ / f₀ * |b - b'|) := by
  refine ⟨fun b hb => hΦ _ (hti b hb), fun b hb b' hb' => ?_⟩
  have h1 := hΦL _ (hti b hb) _ (hti b' hb')
  have h2 := inv_lip hf₀ hslope (hti b hb) (hti b' hb')
  rw [htq b hb, htq b' hb'] at h2
  calc _ ≤ LΦ * |tq b - tq b'| := h1
    _ ≤ LΦ * (|b - b'| / f₀) := mul_le_mul_of_nonneg_left h2 hL
    _ = _ := by ring

/-- **`c_bdd` and `c_lip` for a family of inner ingredients.** -/
theorem ingredients_shift_bounds {n p : ℕ} [NeZero p] {ν : ProbabilityMeasure ℝ} {x : Rows n p}
    {J I : Set ℝ} {v : ℝ} (ing : ∀ b ∈ J, InnerIngredients ν x b v) (G Φ : ℝ → ℝ)
    {f₀ M LΦ : ℝ} (hf₀ : 0 < f₀) (hL : 0 ≤ LΦ)
    (hslope : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → f₀ * (t₂ - t₁) ≤ G t₂ - G t₁)
    (hΦ : ∀ t ∈ I, |Φ t| ≤ M) (hΦL : ∀ t ∈ I, ∀ t' ∈ I, |Φ t - Φ t'| ≤ LΦ * |t - t'|)
    (hG : ∀ b (hb : b ∈ J), G (ing b hb).t = b) (hI : ∀ b (hb : b ∈ J), (ing b hb).t ∈ I)
    (hsh : ∀ b (hb : b ∈ J), (ing b hb).shift = Φ (ing b hb).t) :
    (∀ b (hb : b ∈ J), |(ing b hb).shift| ≤ M) ∧
      (∀ b (hb : b ∈ J), ∀ b' (hb' : b' ∈ J),
        |(ing b hb).shift - (ing b' hb').shift| ≤ LΦ / f₀ * |b - b'|) := by
  classical
  let tq : ℝ → ℝ := fun b => if hb : b ∈ J then (ing b hb).t else 0
  have htq : ∀ b (hb : b ∈ J), tq b = (ing b hb).t := fun b hb => by simp [tq, hb]
  obtain ⟨h1, h2⟩ := shift_of_phi hf₀ hL hslope hΦ hΦL tq
    (fun b hb => by rw [htq b hb]; exact hG b hb) (fun b hb => by rw [htq b hb]; exact hI b hb)
  refine ⟨fun b hb => ?_, fun b hb b' hb' => ?_⟩
  · rw [hsh, ← htq b hb]; exact h1 b hb
  · rw [hsh, hsh, ← htq b hb, ← htq b' hb']; exact h2 b hb b' hb'

variable {n p : ℕ}

theorem liftA_prod_rho0 (x : Rows n p) (j l : Fin p) :
    ∑ i, liftA x id j i * liftA x id l i = rho0 x j l := by
  unfold liftA rho0 Q0
  simp only [id]
  have h : ∀ j, ∑ i, dev x i j * dev x i j = ∑ i, dev x i j ^ 2 := fun j => by simp [sq]
  rw [h, h, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]

/-- The moved cubic lift term. -/
def movedX (x : Rows n p) (u : ℝ) (β : Vec n) (j l : Fin p) : ℝ :=
  ∑ i, (liftA x id j i * (liftR x id u l i + β i) + (liftR x id u j i + β i) * liftA x id l i)

/-- The moved quartic lift term. -/
def movedY (x : Rows n p) (u : ℝ) (β : Vec n) (j l : Fin p) : ℝ :=
  ∑ i, (liftR x id u j i + β i) * (liftR x id u l i + β i)

theorem movedCovG_split (ν : ProbabilityMeasure ℝ) (x : Rows n p) (u : ℝ) (β : Vec n)
    (j l : Fin p) :
    movedCovG ν x u 0 β j l = rho0 x j l + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) * movedX x u β j l +
      ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) * movedY x u β j l := by
  rw [← liftA_prod_rho0]
  unfold movedCovG liftCov movedX movedY movedA movedR
  simp only [Pi.add_apply, Pi.zero_apply, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

variable {m : ℕ}

/-- The moved correction of the linearized shift (`α = 0`). -/
def movedC (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (lam : ℝ) (k : ℕ)
    (B₀ R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (β : Vec n) (S : Finset (Fin (m + 1)))
    (s : ℝ) : ℝ :=
  (∑ j, ∑ l, (movedCovG ν x s 0 β j l - R j l) * hessE lam (-(s • ones (m + 1))) B₀ j l) / 2 +
    corrSum S (movedCJ ν x s 0 β) k

/-- **The shift, identically.** -/
theorem moved_shift_eq (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (lam t : ℝ) (k : ℕ)
    (B₀ R κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S : Finset (Fin (m + 1)))
    (κE g : ℝ) (hg : g ≠ 0) :
    movedC ν x lam k B₀ R (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) S t -
        linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g * g =
      (∑ j, ∑ l, hessE lam (-(t • ones (m + 1))) B₀ j l *
        ((∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
          (movedX x t (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) j l - κX j l) +
         ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1) *
          (movedY x t (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) j l - κY j l))) / 2 +
      (corrSum S (movedCJ ν x t 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g)) k - κE) := by
  unfold movedC linH0 w3H0
  rw [div_mul_cancel₀ _ hg]
  simp only [movedCovG_split]
  have : ∀ a b c : ℝ, a / 2 + c - (b / 2 + κE) = (a - b) / 2 + (c - κE) := fun a b c => by ring
  rw [this]
  congr 2
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- The full Gaussian-side moved vector. -/
def movedV (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n) :
    (Fin n → ℝ × ℝ) → Fin p → ℝ :=
  gaussVec ν (movedA x id 0) (movedR x id s β)

theorem movedCJ_eq (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (J : Finset (Fin p)) :
    movedCJ ν x s 0 β J = ∫ y, cubW ν y * exInd (movedV ν x s β) s J y
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  unfold movedCJ edgeCorr
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [cubW, exInd]
  congr 1
  have hv : rowVec (fun i j => movedA x (enumJ J) 0 j i + (∫ w, w ^ 3 ∂(ν : Measure ℝ)) *
      movedR x (enumJ J) s β j i)
      (fun i j => Real.sqrt ((∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 -
        (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2) * movedR x (enumJ J) s β j i) y =
      fun l => movedV ν x s β y (enumJ J l) := by
    rw [← gaussVec_eq_rowVec]; rfl
  rw [hv]
  by_cases h : ∀ j ∈ J, s ≤ movedV ν x s β y j
  · rw [if_pos h, Set.indicator_of_mem]; · rfl
    exact (forall_mem_enum J _).mp h
  · rw [if_neg h, Set.indicator_of_not_mem]
    intro hm; exact h ((forall_mem_enum J (fun j => s ≤ movedV ν x s β y j)).mpr hm)

/-- The full-dimension moved cubic correction. -/
def movedEdgeFull (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (S : Finset (Fin p)) : ℝ :=
  ∫ y, cubW ν y * noneInd (movedV ν x s β) s S y
    ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The Bonferroni tail of the moved cubic corrections. -/
def movedTail (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (S : Finset (Fin p)) (k : ℕ) : ℝ :=
  ∑ J ∈ S.powersetCard (k + 2), ∫ y, |cubW ν y| * exInd (movedV ν x s β) s J y
    ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

theorem corrSum_moved (ν : ProbabilityMeasure ℝ) (x : Rows n p) (s : ℝ) (β : Vec n)
    (S : Finset (Fin p)) (k : ℕ) :
    |corrSum S (movedCJ ν x s 0 β) k - movedEdgeFull ν x s β S| ≤ movedTail ν x s β S k := by
  have h := corrSum_tail (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (cubW_integrable ν) (gaussVec_measurable ν (movedA x id 0) (movedR x id s β)) s S k
  have he : movedCJ ν x s 0 β = fun J => ∫ y, cubW ν y * exInd (movedV ν x s β) s J y
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    funext (movedCJ_eq ν x s β)
  rw [he]; exact h

/-- The explicit shift bound. -/
def shiftBd (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (lam t : ℝ) (k : ℕ)
    (B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S : Finset (Fin (m + 1))) (κE g : ℝ) : ℝ :=
  (∑ j, ∑ l, |hessE lam (-(t • ones (m + 1))) B₀ j l| *
      (|∫ w, w ^ 3 ∂(ν : Measure ℝ)| *
        |movedX x t (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) j l - κX j l| +
       |(∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1| *
        |movedY x t (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) j l - κY j l|)) / 2 +
    movedTail ν x t (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) S k +
    |movedEdgeFull ν x t (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) S - κE|

/-- **The cancellation bound.** -/
theorem moved_shift_le (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (lam t : ℝ) (k : ℕ)
    (B₀ R κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S : Finset (Fin (m + 1)))
    (κE g : ℝ) (hg : g ≠ 0) :
    |movedC ν x lam k B₀ R (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g) S t -
        linH0 ν x R (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE g * g| ≤
      shiftBd ν x lam t k B₀ κX κY S κE g := by
  rw [moved_shift_eq ν x lam t k B₀ R κX κY S κE g hg]
  set β := linBeta x (hessE lam (-(t • ones (m + 1))) B₀) g
  set H := hessE lam (-(t • ones (m + 1))) B₀
  have hT := corrSum_moved ν x t β S k
  unfold shiftBd
  refine (abs_add _ _).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ ?_
  · rw [abs_div, abs_two]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
  · calc |corrSum S (movedCJ ν x t 0 β) k - κE|
        = |(corrSum S (movedCJ ν x t 0 β) k - movedEdgeFull ν x t β S) +
            (movedEdgeFull ν x t β S - κE)| := by ring_nf
      _ ≤ _ := (abs_add _ _).trans (add_le_add hT le_rfl)

end Section811
end OrdinaryWildThreeHalves
