/-
  Explicit inner data with a general kept-column selector `kf` (Section814E1G/E2G): builds the
  inner ingredients directly (`toIngredientsG`), for Debraj's `retainedFitCDF ν c`.
-/
import SelfNormalized.Section814E2G
import SelfNormalized.Section814InnerFactory

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- Inner data with explicit widths. -/
structure InnerFactoryDataG (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (b v : ℝ) where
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
  -- the inner crossing at the two shifted levels
  δ : ℝ
  Rc : ℝ
  Em₁ : ℝ
  Ed₁ : ℝ
  Em₂ : ℝ
  Ed₂ : ℝ
  Pb : ℝ
  ILm : ℝ
  XDm : ℝ
  ICm : ℝ
  linm : ℝ
  Dm : ℝ
  hDc : DensityLip lam Bm (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) K Rc
  hδ : 0 < δ
  hRc : 2 * δ ≤ Rc
  hfa : |maskCDF (sample ν n) S (movedCols x (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t))) (t + δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) -
    gaussianMaxCDF A (t + δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) - C (t + δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)))| ≤ Em₁
  hda : ∑ j ∈ univ.filter (fun j => j ∉ S),
    (sample ν n).real {w | t + δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) < movedCols x (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w j} ≤ Ed₁
  hfb : |maskCDF (sample ν n) S (movedCols x (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t))) (t - 2 * δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) -
    gaussianMaxCDF A (t - 2 * δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) - C (t - 2 * δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)))| ≤ Em₂
  hdb : ∑ j ∈ univ.filter (fun j => j ∉ S),
    (sample ν n).real {w | t - 2 * δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) < movedCols x (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)) w j} ≤ Ed₂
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
  hv : (Em + Edel + K * (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)) ^ 2 + L * |(linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))|) + Pb +
    (2 * ((|gt lam Bm (t - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)))| + K * Rc) * (3 * δ) +
        2 * ((Em₁ + Ed₁ + (Em₂ + Ed₂)) + |C (t + δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t))) - C (t - 2 * δ - (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH (gt lam Bm t)))|)) +
      (4 / f₀ * (2 * (F.Xs + (F.Pe + XDm) + F.K₀ * ICm + (|gt lam Bm t| + F.K₀ * F.R₀) * ILm +
          (F.L₀ + F.K₀ * F.ic₀) * (linm + 2 * Dm / f₀)) + Dm)) / δ) ≤ v


namespace InnerFactoryDataG

variable {ν : ProbabilityMeasure ℝ} {x : Rows n (m + 1)} {b v : ℝ}

/-- **Explicit inner data give `InnerLinData`.** -/
def toIngredientsG (D : InnerFactoryDataG ν x b v) : InnerIngredients ν x b v where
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
    refine inner_crossing_full ν x _ D.f₀ D.hf 0 _ D.S D.C _ _ D.bad
      (movedStat_measurable x _ 0 _)
      (fun w => D.F.E₁_nonneg D.hf _ _ D.hL₀ D.hXs.le D.hPe D.hR₀ (delW_nonneg ν x D.c _) w)
      (D.F.E₁_integrable _ _ D.hIL D.hlin (delW_integrable ν x D.c _) D.hXDi D.hICi)
      (fun w => delW_nonneg ν x D.c _ w) (delW_integrable ν x D.c _)
      D.A D.Bm D.hl D.hcov D.hK D.hDc D.hδ D.hRc D.hfa D.hda D.hfb D.hdb D.hbad ?_
    refine le_trans ?_ D.hv
    have hq := div_le_div_of_nonneg_right hm D.hδ.le
    linarith

end InnerFactoryDataG

end Section811
end OrdinaryWildThreeHalves
