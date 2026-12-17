/-
  A crossing bound with no remaining random-width or tilt expectations.
  The constants match the scalar inputs of shifted_col_priced.
-/
import SelfNormalized.Section816MeansTilt
import SelfNormalized.Section813TwoHalfRate

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ t Tm s L σ h : ℝ}

def movedPriceAt (k l : ℕ) (ρ b S C : ℝ) : ℝ :=
  48 / 43 * (√(((k + l : ℕ) : ℝ) / l) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) * (2 * C) +
    48 / 43 * (1 / (S * √(l : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ l) +
    (48 / 43 * (√(((k + l : ℕ) : ℝ) / k) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) * (2 * C) +
    48 / 43 * (1 / (S * √(k : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ k))

theorem movedPrice_mean_le {v₁ : Rows k p → ℝ} {v₂ : Rows l p → ℝ} {C : ℝ}
    (h₁ : MeanLe (sample Q k) v₁ C) (h₂ : MeanLe (sample Q l) v₂ C) (ρ b S : ℝ) :
    movedPrice Q k l ρ b S v₁ v₂ ≤ movedPriceAt k l ρ b S C := by
  unfold movedPrice movedPriceAt
  have e₁ := h₁.le
  have e₂ := h₂.le
  gcongr

theorem movedPrice_nonneg {v₁ : Rows k p → ℝ} {v₂ : Rows l p → ℝ}
    (h₁ : ∀ a, 0 ≤ v₁ a) (h₂ : ∀ a, 0 ≤ v₂ a) {ρ S : ℝ} (hρ : 0 ≤ ρ)
    (hS : 0 ≤ S) (Q : ProbabilityMeasure (Vec p)) (b : ℝ) :
    0 ≤ movedPrice Q k l ρ b S v₁ v₂ := by
  have e₁ : 0 ≤ ∫ a, v₁ a ∂(sample Q k) := integral_nonneg h₁
  have e₂ : 0 ≤ ∫ a, v₂ a ∂(sample Q l) := integral_nonneg h₂
  unfold movedPrice
  positivity

def tiltExponent (M L a β h : ℝ) : ℝ :=
  a ^ 2 / 2 + |a| * (M / h ^ 3) + |β| * (M / h ^ 2) +
    (2 * |a| * |β| + β ^ 2 / 2 + 4 * ((4 + exp 1) * exp L) *
      (|a| ^ 3 + |β| ^ 3 * (h ^ 2 + 1))) * (1 + M)

theorem twoTilt_signed_mgf (d : dataClass P M κ K) (j : Fin p) (hh : 0 < h)
    {a β : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (lev : ∀ y, |a * cut h y + σ * β * (cut h y ^ 2 - 1)| ≤ L) :
    (∫ x, exp (twoTilt a β σ h j x) ∂sample P N) ≤ exp (N * tiltExponent M L a β h) := by
  have z := twoTilt_mgf (n := N) P d j hh lev
  rcases hσ with rfl | rfl <;> simpa [tiltExponent] using z

def outerColumnPrice (k l : ℕ) (M Cm L s h ρ b S C : ℝ) : ℝ :=
  let N := k + l
  exp (1 - s ^ 2) * (2 * (exp (N * tiltExponent M L (s / sqrt N) (s ^ 2 / N) h) *
      movedPriceAt k l ρ b S C)) +
    N * (M / h ^ 4) * (Cm * exp (-((s - 3 / s) ^ 2) / 2) / (s - 3 / s))

/-- A half width with a deterministic mean numerator.  The two arguments of J
are the density bound and the normalized variance cost of the row law. -/
structure WidthAt (P : ProbabilityMeasure (Vec p)) (N : ℕ) (w : Rows k p → ℝ)
    (J : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable w
  nonneg : ∀ a, 0 ≤ w a
  price : ∀ {Q : ProbabilityMeasure (Vec p)} {A B U : ℝ}, HalfLaw P Q A B → halfCost N A B = U / N →
    MeanLe (sample Q k) w (J A U / N)

namespace WidthAt

variable {w v : Rows k p → ℝ} {J I : ℝ → ℝ → ℝ}

theorem add (hw : WidthAt P N w J) (hv : WidthAt P N v I) :
    WidthAt P N (fun a => w a + v a) (fun A U => J A U + I A U) := by
  refine ⟨hw.meas.add hv.meas, fun a => add_nonneg (hw.nonneg a) (hv.nonneg a), ?_⟩
  intro Q A B U law hD
  rw [add_div]
  exact (hw.price law hD).add (hv.price law hD)

theorem scale (hw : WidthAt P N w J) {c : ℝ} (hc : 0 ≤ c) :
    WidthAt P N (fun a => c * w a) (fun A U => c * J A U) := by
  refine ⟨measurable_const.mul hw.meas, fun a => mul_nonneg hc (hw.nonneg a), ?_⟩
  intro Q A B U law hD
  rw [mul_div_assoc]
  exact (hw.price law hD).scale hc

theorem const (P : ProbabilityMeasure (Vec p)) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    WidthAt P N (fun _ : Rows k p => c / N) (fun _ _ => c) := by
  refine ⟨measurable_const, fun _ => by positivity, ?_⟩
  intro Q A B U law hD
  exact ⟨integrable_const _, by simp⟩

theorem w3H0 [NeZero p] (data : Section811.dataClass6 P M κ K M₆)
    (hn : 0 < N) (hk : k ≤ N) (ν : ProbabilityMeasure ℝ) (t : ℝ) (ht : 0 ≤ Tm)
    (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ) :
    WidthAt P N (w3H0Half (k := k) N P ν t Tm Reg H) (fun A U => centreNumer M M₆ A U t Tm ν H) :=
  ⟨w3H0Half_measurable _ _ _ _ _ _ _, w3H0Half_nonneg _ _ _ _ ht _ _,
    fun law hD => w3H0Half_rate data law hn hk hD.le ν t ht Reg H⟩

def stripCost (N : ℕ) (M L s E : ℝ) (J : ℝ → ℝ → ℝ) : ℝ :=
  5 / 4 * J (exp (2 * L)) (tiltNumer N M L s) + (2 * s + 1 / s) * (tiltNumer N M L s * M) +
    s / 2 * (tiltNumer N M L s * E)

theorem strip (hw : WidthAt P N w J) (data : dataClass P M κ K) (hn : 0 < N) (hk : k ≤ N)
    {φ : Vec p → ℝ} {E : ℝ} (hf : RowMoment P φ 0 (E / N)) (hs : 0 < s) (hh : 0 ≤ h) (j : Fin p)
    (hσ : σ = 1 ∨ σ = -1) (cap : ∀ y, |rowG (s / sqrt N) (s ^ 2 / N) σ h j y| ≤ L) :
    MeanLe (sample (rowTilt P (rowG (s / sqrt N) (s ^ 2 / N) σ h j)
        (rowG_measurable _ _ _ _ _) cap) k) (stripHalf N s φ j w)
      (stripCost N M L s E J / N) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have ha : 0 ≤ s / sqrt N := by positivity
  have hb : 0 ≤ s ^ 2 / N := by positivity
  have law := HalfLaw.rowG_tilt data j hh ha hb (by positivity) hσ cap
  have wm := hw.price law (tiltCost_eq hn M L s)
  refine (law.stripHalf_mean data hk hs hf j wm).enlarge ?_
  rw [tiltCost_eq hn]
  unfold stripPrice stripCost
  apply le_of_eq
  field_simp
  ring

end WidthAt

/-- Scalar upper bound on the fully shifted crossing. -/
def widthCrossPrice (k l p : ℕ) (M Cm L s h ρ b S E : ℝ) (J : ℝ → ℝ → ℝ) : ℝ :=
  let N := k + l
  (4 * s * J 1 1 + s ^ 2 * E) / N +
    p * outerColumnPrice k l M Cm L s h ρ b S (WidthAt.stripCost N M L s E J / N)

set_option maxHeartbeats 1600000 in
/-- A crossing priced using the ordinary mean and the two diagonal tilts. -/
theorem priced_width_cross [NeZero k] [NeZero l] [NeZero (k + l)] [NeZero p]
    (data : dataClass P M κ K) {φ : Vec p → ℝ} {E : ℝ}
    (hf : RowMoment P φ 0 (E / ((k + l : ℕ) : ℝ)))
    {w₁ : Rows k p → ℝ} {w₂ : Rows l p → ℝ} {J : ℝ → ℝ → ℝ}
    (hw₁ : WidthAt P (k + l) w₁ J) (hw₂ : WidthAt P (k + l) w₂ J)
    {τm Cm : ℝ} (mills : ScalarIIDMills M τm Cm) (Cn : 0 ≤ Cm)
    (s3 : 3 ≤ s) (hh : 0 < h) (n4 : 4 ≤ k + l)
    (range : 2 * ((1 + (s - 3 / s)) ^ 3 / sqrt ((k + l : ℕ) : ℝ)) ≤ τm)
    (lev : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ y : ℝ,
      |(s / sqrt ((k + l : ℕ) : ℝ)) * cut h y + σ * (s ^ 2 / ((k + l : ℕ) : ℝ)) * (cut h y ^ 2 - 1)| ≤ L)
    {Cstar bC ρ : ℝ} (hM1 : DoubleWild.ProjCramer P Cstar bC ρ (k + l))
    (hJ : 1 ≤ ⌈Cstar * Real.log (Real.exp 1 * ((k + l : ℕ) : ℝ))⌉₊)
    {b S ρ' : ℝ} (hb : 0 < b) (hbC : bC ≤ b) (h2b : 2 * b ≤ S)
    (hρ' : ρ + S * sqrt (E / ((k + l : ℕ) : ℝ)) +
        2 * exp (2 * L) * (s / sqrt ((k + l : ℕ) : ℝ) + 2 * (s ^ 2 / ((k + l : ℕ) : ℝ))) ≤ ρ')
    (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1) :
    (sample P (k + l)).real {x | |score x + Section811.rowSumH φ x - s| ≤ halvesWidth w₁ w₂ x} ≤
      widthCrossPrice k l p M Cm L s h ρ' b S E J := by
  let N := k + l
  have hn : 0 < k + l := by omega
  have hs : 0 < s := by linarith
  have hS : 0 ≤ S := by linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  let a := s / sqrt N
  let β := s ^ 2 / N
  have ha : 0 ≤ a := by unfold a; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  let C := WidthAt.stripCost N M L s E J / N
  have hn₁ := hw₁.nonneg
  have hn₂ := hw₂.nonneg
  have hD : halfCost N 1 0 = 1 / N := by simp [halfCost]
  have z := shifted_cross_union_sq hs hf hw₁.meas hw₂.meas hn₁ hn₂
    (hw₁.price (HalfLaw.base P) hD) (hw₂.price (HalfLaw.base P) hD)
  refine z.trans (add_le_add ?_ ?_)
  · change _ ≤ (4 * s * J 1 1 + s ^ 2 * E) / N
    exact le_of_eq (by ring)
  change _ ≤ (p : ℝ) * outerColumnPrice k l M Cm L s h ρ' b S C
  have constSum (c : ℝ) : (p : ℝ) * c = ∑ _i : Fin p, c := by simp
  rw [constSum]
  refine Finset.sum_le_sum fun j _ => ?_
  let T (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) := rowTilt P (rowG a β σ h j)
    (rowG_measurable _ _ _ _ _) (fun y => lev σ hσ (y j))
  have h₁ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      MeanLe (sample (T σ hσ) k) (stripHalf N s φ j w₁) C :=
    hw₁.strip data hn (Nat.le_add_right k l) hf hs hh.le j hσ (fun y => lev σ hσ (y j))
  have h₂ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      MeanLe (sample (T σ hσ) l) (stripHalf N s φ j w₂) C :=
    hw₂.strip data hn (Nat.le_add_left l k) hf hs hh.le j hσ (fun y => lev σ hσ (y j))
  have hr (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ρ + S * (∫ y, |φ y| ∂(P : Measure (Vec p))) +
        2 * exp (2 * L) * ∫ y, |rowG a β σ h j y| ∂(P : Measure (Vec p)) ≤ ρ' :=
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf.sq.abs_of_sq hf.meas).le hS))
      (mul_le_mul_of_nonneg_left (rowG_abs_int P data j hh.le ha hβ hσ) (by positivity))).trans hρ'
  have col := shifted_col_priced P data mills Cn j s3 hh n4 range lev hM1 hJ φ hf.meas hf.integrable
    hb hbC h2b hr hρ0 hρ1 w₁ w₂ hw₁.meas hw₂.meas
    hn₁ hn₂ (fun σ hσ => (h₁ σ hσ).integrable) (fun σ hσ => (h₂ σ hσ).integrable)
  have one (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      (∫ x, exp (twoTilt a β σ h j x) ∂sample P N) *
        movedPrice (T σ hσ) k l ρ' b S (stripHalf N s φ j w₁) (stripHalf N s φ j w₂) ≤
      exp (N * tiltExponent M L a β h) * movedPriceAt k l ρ' b S C :=
    mul_le_mul (twoTilt_signed_mgf data j hh hσ (lev σ hσ))
      (movedPrice_mean_le (h₁ σ hσ) (h₂ σ hσ) ρ' b S)
      (movedPrice_nonneg (stripHalf_nonneg N hs φ j hn₁) (stripHalf_nonneg N hs φ j hn₂)
        hρ0 hS (T σ hσ) b) (exp_pos _).le
  have both := add_le_add (one 1 (Or.inl rfl)) (one (-1) (Or.inr rfl))
  rw [← two_mul] at both
  exact col.trans (add_le_add (mul_le_mul_of_nonneg_left both (exp_pos _).le) le_rfl)

set_option maxHeartbeats 1600000 in
/-- Use the explicit ordinary gate and both tilted prices.  All integrability,
variance, drift and tilt-mgf requirements are discharged from the data class. -/
theorem w3H0_cross [NeZero k] [NeZero l] [NeZero (k + l)] [NeZero p]
    (d : Section811.dataClass6 P M κ K M₆) (ν : ProbabilityMeasure ℝ) (t : ℝ)
    (ht : 0 ≤ Tm) (Reg : Finset (Fin p)) (H : Matrix (Fin p) (Fin p) ℝ)
    {τm Cm : ℝ} (mills : ScalarIIDMills M τm Cm) (Cn : 0 ≤ Cm)
    (s3 : 3 ≤ s) (hh : 0 < h) (n4 : 4 ≤ k + l)
    (range : 2 * ((1 + (s - 3 / s)) ^ 3 / sqrt ((k + l : ℕ) : ℝ)) ≤ τm)
    (lev : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ y : ℝ,
      |(s / sqrt ((k + l : ℕ) : ℝ)) * cut h y + σ * (s ^ 2 / ((k + l : ℕ) : ℝ)) * (cut h y ^ 2 - 1)| ≤ L)
    {Cstar bC ρ : ℝ} (hM1 : DoubleWild.ProjCramer P Cstar bC ρ (k + l))
    (hJ : 1 ≤ ⌈Cstar * Real.log (Real.exp 1 * ((k + l : ℕ) : ℝ))⌉₊)
    {b S ρ' : ℝ} (hb : 0 < b) (hbC : bC ≤ b) (h2b : 2 * b ≤ S)
    (hρ' : ρ + S * sqrt (rhoEnergy M H / ((k + l : ℕ) : ℝ)) +
        2 * exp (2 * L) * (s / sqrt ((k + l : ℕ) : ℝ) + 2 * (s ^ 2 / ((k + l : ℕ) : ℝ))) ≤ ρ')
    (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1) :
    let N := k + l
    let W : Rows N p → ℝ := halvesWidth (w3H0Half N P ν t Tm Reg H) (w3H0Half N P ν t Tm Reg H)
    (sample P N).real {x | |score x + Section811.rowSumH (rhoPhi N P H) x - s| ≤ W x} ≤
      (4 * s * centreNumer M M₆ 1 1 t Tm ν H + s ^ 2 * rhoEnergy M H) / N +
      p * outerColumnPrice k l M Cm L s h ρ' b S (stripNumer M M₆ L s t Tm ν H N / N) := by
  have hn : 0 < k + l := by omega
  exact priced_width_cross (E := rhoEnergy M H) d.1 (rhoPhi_moment d.1 H (k + l))
    (WidthAt.w3H0 d hn (Nat.le_add_right k l) ν t ht Reg H)
    (WidthAt.w3H0 d hn (Nat.le_add_left l k) ν t ht Reg H)
    mills Cn s3 hh n4 range lev hM1 hJ hb hbC h2b hρ' hρ0 hρ1

end OrdinaryWildThreeHalves.Section813
