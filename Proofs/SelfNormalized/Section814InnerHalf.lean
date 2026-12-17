/-
  Inner crossing at the full rate (GAP 5 fix, part 4): the crossing field of the inner
  ingredients from the half-sample weight crossing (`maxCross_le`, `colCross_le`), replacing the
  shrinking-margin Markov step of `inner_crossing_full`. `InnerFactoryDataH` is
  `InnerFactoryDataG` with these crossing fields.
-/
import SelfNormalized.Section814InnerFactoryG
import SelfNormalized.Section814WeightMax

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

theorem markov_real (μ : Measure (Vec n)) [IsFiniteMeasure μ] (V : Vec n → ℝ) (hV : ∀ w, 0 ≤ V w)
    (hi : Integrable V μ) {ω₀ : ℝ} (hω : 0 < ω₀) :
    μ.real {w | ω₀ < V w} ≤ (∫ w, V w ∂μ) / ω₀ := by
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hV) hi ω₀
  have hsub : μ.real {w | ω₀ < V w} ≤ μ.real {w | ω₀ ≤ V w} :=
    measureReal_mono fun w (hw : ω₀ < V w) => show ω₀ ≤ V w from hw.le
  rw [le_div_iff₀ hω]
  have : ω₀ * μ.real {w | ω₀ ≤ V w} ≤ ∫ w, V w ∂μ := h
  nlinarith

/-- **Inner crossing by the half-sample weight crossing.** Fixed-margin Markov for the widths and
the lifted shift, retained columns through their column crossings, the rest through exceedance
at the lowered level. -/
theorem inner_crossing_half (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (h₀ t f₀ Pre : ℝ)
    (β : Vec n) (T : Finset (Fin (m + 1))) {ω₀ : ℝ} (hω : 0 < ω₀) {E₁ E₂ : Vec n → ℝ}
    (h0₁ : ∀ w, 0 ≤ E₁ w) (hi₁ : Integrable E₁ (sample ν n))
    (h0₂ : ∀ w, 0 ≤ E₂ w) (hi₂ : Integrable E₂ (sample ν n)) (hf : 0 < f₀) {bad : Set (Vec n)}
    {Pb Gm X₁ X₂ Y M : ℝ} (hbad : (sample ν n).real bad ≤ Pb)
    (hG : (sample ν n).real {w | ω₀ < |liftSum (0 : Vec n) β w|} ≤ Gm)
    (hX₁ : ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum (0 : Vec n) β w -
        (t - h₀)| ≤ 2 * (2 * E₁ w / f₀) ∧ 2 * (2 * E₁ w / f₀) ≤ ω₀ ∧
        |liftSum (0 : Vec n) β w| ≤ ω₀} ≤ X₁)
    (hX₂ : ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum (0 : Vec n) β w -
        (t - h₀)| ≤ 2 * (2 * E₂ w / f₀) ∧ 2 * (2 * E₂ w / f₀) ≤ ω₀ ∧
        |liftSum (0 : Vec n) β w| ≤ ω₀} ≤ X₂)
    (hY : (sample ν n).real {w | ∃ j ∉ T, (t - h₀) - 2 * ω₀ ≤ column (resample x w) j} ≤ Y)
    (hM : (∫ w, 2 * (2 * E₁ w / f₀) ∂(sample ν n)) + ∫ w, 2 * (2 * E₂ w / f₀) ∂(sample ν n) ≤ M) :
    Pre + (sample ν n).real bad +
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum (0 : Vec n) β w) - t| ≤
        2 * (2 * E₁ w / f₀)} +
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum (0 : Vec n) β w) - t| ≤
        2 * (2 * E₂ w / f₀)} ≤
      Pre + Pb + (M / ω₀ + 2 * Gm + (X₁ + X₂) + 2 * Y) := by
  have key : ∀ (E : Vec n → ℝ), (∀ w, 0 ≤ E w) → Integrable E (sample ν n) → ∀ {X : ℝ},
      ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum (0 : Vec n) β w -
        (t - h₀)| ≤ 2 * (2 * E w / f₀) ∧ 2 * (2 * E w / f₀) ≤ ω₀ ∧
        |liftSum (0 : Vec n) β w| ≤ ω₀} ≤ X →
      (sample ν n).real {w | |score (resample x w) + (h₀ + liftSum (0 : Vec n) β w) - t| ≤
        2 * (2 * E w / f₀)} ≤
        (∫ w, 2 * (2 * E w / f₀) ∂(sample ν n)) / ω₀ + Gm + X + Y := by
    intro E h0 hi X hX
    have hm := maxCross_le (sample ν n) x T (fun w => liftSum (0 : Vec n) β w)
      (fun w => 2 * (2 * E w / f₀)) (t - h₀) ω₀
    have hV0 : ∀ w, 0 ≤ 2 * (2 * E w / f₀) := fun w => by have := h0 w; positivity
    have hVi : Integrable (fun w => 2 * (2 * E w / f₀)) (sample ν n) :=
      ((hi.const_mul 2).div_const f₀).const_mul 2
    have mk := markov_real (sample ν n) _ hV0 hVi hω
    have e : {w | |score (resample x w) + (h₀ + liftSum (0 : Vec n) β w) - t| ≤
        2 * (2 * E w / f₀)} = {w | |score (resample x w) + liftSum (0 : Vec n) β w - (t - h₀)| ≤
        2 * (2 * E w / f₀)} := by
      ext w; simp only [Set.mem_setOf_eq]
      rw [show score (resample x w) + (h₀ + liftSum (0 : Vec n) β w) - t =
        score (resample x w) + liftSum (0 : Vec n) β w - (t - h₀) by ring]
    rw [e]
    linarith
  have k1 := key E₁ h0₁ hi₁ hX₁
  have k2 := key E₂ h0₂ hi₂ hX₂
  have hω' : 0 < ω₀ := hω
  have hdiv : (∫ w, 2 * (2 * E₁ w / f₀) ∂(sample ν n)) / ω₀ +
      (∫ w, 2 * (2 * E₂ w / f₀) ∂(sample ν n)) / ω₀ ≤ M / ω₀ := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hM hω.le
  linarith

/-- Inner data with explicit widths; the crossing is charged by the half-sample weight crossing. -/
structure InnerFactoryDataH (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (b v : ℝ) where
  A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  lam : ℝ
  hl : 0 < lam
  hcov : ∀ r : Fin (m + 1) → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
    ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2
  t : ℝ
  c : ℝ
  f₀ : ℝ
  K : ℝ
  R : ℝ
  L : ℝ
  Em : ℝ
  Edel : ℝ
  S : Finset (Fin (m + 1))
  C : ℝ → ℝ
  hK : 0 ≤ K
  hD : DensityLip lam Bm t K R
  hf : 0 < f₀
  hGt : gaussianMaxCDF A t = b
  d : ℕ
  k : ℕ
  κX : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  κE : ℝ
  κH : ℝ
  hR : |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))| ≤ R
  hfull : |maskCDF (sample ν n) S (movedCols x (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t))) (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) - gaussianMaxCDF A (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) -
    C (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)))| ≤ Em
  hdel : ∑ j ∈ univ.filter (fun j => j ∉ S),
      (sample ν n).real {w | t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) < movedCols x (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w j} ≤ Edel
  hC : |C (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) - C t| ≤ L * |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))|
  bad : Set (Vec n)
  Rs : ℝ
  kf : Rows n (m + 1) → Finset (Fin (m + 1))
  F : RetainedFactoryG ν d x t k A Bm κX κY lam kf κE κH bad Rs c
  hL₀ : 0 ≤ F.L₀
  hR₀ : 0 ≤ F.R₀
  hXs : 0 < F.Xs
  hPe : 0 ≤ F.Pe
  hslope : 4 * (F.L₀ + F.K₀ * F.ic₀) ≤ f₀
  hrange : ∀ w ∉ bad, |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w| +
    2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) f₀ (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) (delW ν x c (t - Rs)) w + delW ν x c (t - Rs) w) / f₀ ≤ Rs
  slopeR : ∀ w ∉ bad, gaussianMaxCDF A t + f₀ * (2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) f₀ (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) (delW ν x c (t - Rs)) w + delW ν x c (t - Rs) w) / f₀) ≤
    gaussianMaxCDF A (t + 2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) f₀ (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) (delW ν x c (t - Rs)) w + delW ν x c (t - Rs) w) / f₀)
  slopeL : ∀ w ∉ bad, gaussianMaxCDF A (t - 2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) f₀ (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) (delW ν x c (t - Rs)) w + delW ν x c (t - Rs) w) / f₀) ≤
    gaussianMaxCDF A t - f₀ * (2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) f₀ (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) (delW ν x c (t - Rs)) w + delW ν x c (t - Rs) w) / f₀)
  -- the inner crossing via the half-sample weight crossing (fixed margin `ω₀`)
  ω₀ : ℝ
  hω₀ : 0 < ω₀
  T : Finset (Fin (m + 1))
  Pb : ℝ
  ILm : ℝ
  XDm : ℝ
  ICm : ℝ
  linm : ℝ
  Dm : ℝ
  Gm : ℝ
  X₁ : ℝ
  X₂ : ℝ
  Y : ℝ
  hbad : (sample ν n).real bad ≤ Pb
  hIL : Integrable F.IL (sample ν n)
  hlin : Integrable (fun w => |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w|) (sample ν n)
  hILm : ∫ w, F.IL w ∂(sample ν n) ≤ ILm
  hXDi : Integrable F.XD (sample ν n)
  hXDm : ∫ w, F.XD w ∂(sample ν n) ≤ XDm
  hICi : Integrable (fun w => F.icw w ^ 2) (sample ν n)
  hICm : ∫ w, F.icw w ^ 2 ∂(sample ν n) ≤ ICm
  hlinm : ∫ w, |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w| ∂(sample ν n) ≤ linm
  hDm : ∫ w, delW ν x c (t - Rs) w ∂(sample ν n) ≤ Dm
  hG : (sample ν n).real {w | ω₀ < |liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w|} ≤ Gm
  hX₁ : ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w - (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)))| ≤ 2 * (2 * F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) f₀ (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) (delW ν x c (t - Rs)) w / f₀) ∧ 2 * (2 * F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) f₀ (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w) (delW ν x c (t - Rs)) w / f₀) ≤ ω₀ ∧ |liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w| ≤ ω₀} ≤ X₁
  hX₂ : ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w - (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)))| ≤ 2 * (2 * delW ν x c (t - Rs) w / f₀) ∧ 2 * (2 * delW ν x c (t - Rs) w / f₀) ≤ ω₀ ∧ |liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w| ≤ ω₀} ≤ X₂
  hY : (sample ν n).real {w | ∃ j ∉ T, (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) - 2 * ω₀ ≤ column (resample x w) j} ≤ Y
  hv : (Em + Edel + K * (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) ^ 2 + L * |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))|) + Pb +
    ((4 / f₀ * (2 * (F.Xs + (F.Pe + XDm) + F.K₀ * ICm + (|gt lam Bm t| + F.K₀ * F.R₀) * ILm +
          (F.L₀ + F.K₀ * F.ic₀) * (linm + 2 * Dm / f₀)) + Dm)) / ω₀ + 2 * Gm + (X₁ + X₂) + 2 * Y) ≤ v


namespace InnerFactoryDataH

variable {ν : ProbabilityMeasure ℝ} {x : Rows n (m + 1)} {b v : ℝ}

/-- **Explicit inner data with the half-sample crossing give the inner ingredients.** -/
def toIngredientsH (D : InnerFactoryDataH ν x b v) : InnerIngredients ν x b v where
  A := D.A
  Bm := D.Bm
  lam := D.lam
  hl := D.hl
  hcov := D.hcov
  t := D.t
  c := D.c
  f₀ := D.f₀
  h₀ := linH0d ν x (fun j l => ∑ a, D.A j a * D.A l a) (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) D.κX D.κY D.κE D.κH (gt D.lam D.Bm D.t)
  K := D.K
  R := D.R
  L := D.L
  Em := D.Em
  Edel := D.Edel
  α := 0
  β := linBeta x (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) (gt D.lam D.Bm D.t)
  S := D.S
  E₁ := D.F.E₁ (linH0d ν x (fun j l => ∑ a, D.A j a * D.A l a) (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) D.κX D.κY D.κE D.κH (gt D.lam D.Bm D.t)) D.f₀
    (fun w => liftSum (0 : Vec n) (linBeta x (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) (gt D.lam D.Bm D.t)) w)
    (delW ν x D.c (D.t - D.Rs))
  E₂ := delW ν x D.c (D.t - D.Rs)
  bad := D.bad
  C := D.C
  hK := D.hK
  hD := D.hD
  hR := D.hR
  hf := D.hf
  hGt := D.hGt
  hE := fun w hw => by
    have h1 := D.F.E₁_nonneg (h₀ := linH0d ν x (fun j l => ∑ a, D.A j a * D.A l a) (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) D.κX D.κY D.κE D.κH (gt D.lam D.Bm D.t)) D.hf
      (fun w => liftSum (0 : Vec n) (linBeta x (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) (gt D.lam D.Bm D.t)) w)
      (delW ν x D.c (D.t - D.Rs)) D.hL₀ D.hXs.le D.hPe D.hR₀ (delW_nonneg ν x D.c _) w
    have h2 : 2 * D.F.Xs ≤ D.F.E₁ (linH0d ν x (fun j l => ∑ a, D.A j a * D.A l a) (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) D.κX D.κY D.κE D.κH (gt D.lam D.Bm D.t)) D.f₀
        (fun w => liftSum (0 : Vec n) (linBeta x (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) (gt D.lam D.Bm D.t)) w)
        (delW ν x D.c (D.t - D.Rs)) w := by
      unfold RetainedFactoryG.E₁
      have := D.F.hIL w; have := D.F.hXD w; have := D.F.hK₀; have := D.F.hic₀; have := D.hR₀; have := D.hPe
      have := delW_nonneg ν x D.c (D.t - D.Rs) w
      have h3 : 0 ≤ (|gt D.lam D.Bm D.t| + D.F.K₀ * D.F.R₀) * D.F.IL w := by positivity
      have h4 : 0 ≤ (D.F.L₀ + D.F.K₀ * D.F.ic₀) * (|linH0d ν x (fun j l => ∑ a, D.A j a * D.A l a) (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) D.κX D.κY D.κE D.κH (gt D.lam D.Bm D.t) + liftSum (0 : Vec n) (linBeta x (hessE D.lam (-(D.t • ones (m + 1))) D.Bm) (gt D.lam D.Bm D.t)) w| + 2 * delW ν x D.c (D.t - D.Rs) w / D.f₀) := by
        have := D.hL₀
        have : 0 ≤ 2 * delW ν x D.c (D.t - D.Rs) w / D.f₀ := div_nonneg (by linarith) D.hf.le
        positivity
      have := D.F.hicw w
      have h5 : 0 ≤ D.F.K₀ * D.F.icw w ^ 2 := by positivity
      linarith
    have := delW_nonneg ν x D.c (D.t - D.Rs) w
    have := D.hXs
    linarith
  slopeR := D.slopeR
  slopeL := D.slopeL
  retained := D.F.retained_boundG D.hf (delW ν x D.c (D.t - D.Rs)) D.hL₀ D.hslope
    (fun w _ => by
      have := D.F.hIL w; have := D.F.hXD w; have := D.F.hK₀; have := D.F.hic₀; have := D.hR₀; have := D.hPe
      have := D.hXs
      have h3 : 0 ≤ (|gt D.lam D.Bm D.t| + D.F.K₀ * D.F.R₀) * D.F.IL w := by positivity
      have := D.F.hicw w
      have h5 : 0 ≤ D.F.K₀ * D.F.icw w ^ 2 := by positivity
      linarith)
    (fun w _ => delW_nonneg ν x D.c _ w) D.hrange
  deletion := D.F.deletion_field D.hf _ _ _
    (fun w _ => D.F.E₁_nonneg D.hf _ _ D.hL₀ D.hXs.le D.hPe D.hR₀ (delW_nonneg ν x D.c _) w)
    D.hrange
  hfull := D.hfull
  hdel := D.hdel
  hC := D.hC
  crossing := by
    have hm := D.F.crossing_means D.hf _ D.hIL D.hlin D.hILm D.hlinm D.hR₀ D.hL₀ D.hXDi D.hXDm D.hDm D.hICi D.hICm
    refine le_trans ?_ D.hv
    exact inner_crossing_half ν x _ _ _ _ _ D.T D.hω₀
      (fun w => D.F.E₁_nonneg D.hf _ _ D.hL₀ D.hXs.le D.hPe D.hR₀ (delW_nonneg ν x D.c _) w)
      (D.F.E₁_integrable _ _ D.hIL D.hlin (delW_integrable ν x D.c _) D.hXDi D.hICi)
      (fun w => delW_nonneg ν x D.c _ w) (delW_integrable ν x D.c _)
      D.hf D.hbad D.hG D.hX₁ D.hX₂ D.hY hm

end InnerFactoryDataH

end Section811
end OrdinaryWildThreeHalves
