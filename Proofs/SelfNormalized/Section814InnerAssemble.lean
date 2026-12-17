/-
  Assembly of the inner data `InnerFactoryDataH` from a retained factory, the Gaussian maximum
  regularity input, and row-quadratic widths on a good weight set: the slopes and the density
  curvature come from `GaussMaxRegular`, the column crossings `X₁`, `X₂` from `hX₁_of_rq` /
  `hX₂_of_rq`, the mean of `IL` from `RQ.integral_le`.
-/
import SelfNormalized.Section814InnerX
import SelfNormalized.Section814InnerHalf
import SelfNormalized.Section814GaussReg
import SelfNormalized.Section814RQSample

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- The inner centre. -/
abbrev h0F (ν : ProbabilityMeasure ℝ) (x : Rows n (m + 1)) (A Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (lam t : ℝ) (κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH : ℝ) : ℝ :=
  linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) Bm) κX κY κE κH
    (gt lam Bm t)

/-- The inner lift coefficients. -/
abbrev betaF (x : Rows n (m + 1)) (Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam t : ℝ) : Vec n :=
  linBeta x (hessE lam (-(t • ones (m + 1))) Bm) (gt lam Bm t)

/-- **Inner data from a factory, Gaussian regularity and widths.** -/
def InnerFactoryDataH.assemble [NeZero (m + 1)] {ν : ProbabilityMeasure ℝ} {x : Rows n (m + 1)}
    {b v : ℝ} {κP KP η c₁ C₂ r₀ : ℝ} (Hreg : GaussMaxRegular κP KP η c₁ C₂ r₀)
    (A Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : ℝ) (hP : PopFactor κP KP A Bm lam)
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1) (t : ℝ) (hGt : gaussianMaxCDF A t = b)
    (hb : b ∈ Set.Icc (η / 2) (1 - η / 2)) (hC₂ : 0 ≤ C₂)
    (c f₀ L Em Edel : ℝ) (S : Finset (Fin (m + 1))) (C : ℝ → ℝ) (hf : 0 < f₀) (hf₁ : f₀ ≤ c₁)
    (d k : ℕ) (κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH : ℝ)
    (hfull : |maskCDF (sample ν n) S (movedCols x (0 : Vec n) (betaF x Bm lam t))
      (t - h0F ν x A Bm lam t κX κY κE κH) - gaussianMaxCDF A (t - h0F ν x A Bm lam t κX κY κE κH) -
      C (t - h0F ν x A Bm lam t κX κY κE κH)| ≤ Em)
    (hdel : ∑ j ∈ univ.filter (fun j => j ∉ S), (sample ν n).real
      {w | t - h0F ν x A Bm lam t κX κY κE κH < movedCols x (0 : Vec n) (betaF x Bm lam t) w j} ≤ Edel)
    (hC : |C (t - h0F ν x A Bm lam t κX κY κE κH) - C t| ≤ L * |h0F ν x A Bm lam t κX κY κE κH|)
    (bad : Set (Vec n)) (Rs : ℝ) (kf : Rows n (m + 1) → Finset (Fin (m + 1)))
    (F : RetainedFactoryG ν d x t k A Bm κX κY lam kf κE κH bad Rs c)
    (hL₀ : 0 ≤ F.L₀) (hR₀ : 0 ≤ F.R₀) (hXs : 0 < F.Xs) (hPe : 0 ≤ F.Pe)
    (hslope : 4 * (F.L₀ + F.K₀ * F.ic₀) ≤ f₀) (hRs : Rs ≤ r₀)
    (hrange : ∀ w ∉ bad, |h0F ν x A Bm lam t κX κY κE κH + liftSum (0 : Vec n) (betaF x Bm lam t) w| +
      2 * (F.E₁ (h0F ν x A Bm lam t κX κY κE κH) f₀ (fun w => liftSum (0 : Vec n) (betaF x Bm lam t) w)
        (delW ν x c (t - Rs)) w + delW ν x c (t - Rs) w) / f₀ ≤ Rs)
    -- crossing data
    (ω₀ : ℝ) (hω₀ : 0 < ω₀) (T : Finset (Fin (m + 1))) (Pb XDm ICm linm Dm Gm Y : ℝ)
    (hbad : (sample ν n).real bad ≤ Pb)
    (hlin : Integrable (fun w => |h0F ν x A Bm lam t κX κY κE κH +
      liftSum (0 : Vec n) (betaF x Bm lam t) w|) (sample ν n))
    (hXDi : Integrable F.XD (sample ν n)) (hXDm : ∫ w, F.XD w ∂(sample ν n) ≤ XDm)
    (hICi : Integrable (fun w => F.icw w ^ 2) (sample ν n))
    (hICm : ∫ w, F.icw w ^ 2 ∂(sample ν n) ≤ ICm)
    (hlinm : ∫ w, |h0F ν x A Bm lam t κX κY κE κH + liftSum (0 : Vec n) (betaF x Bm lam t) w|
      ∂(sample ν n) ≤ linm)
    (hDm : ∫ w, delW ν x c (t - Rs) w ∂(sample ν n) ≤ Dm)
    (hG : (sample ν n).real {w | ω₀ < |liftSum (0 : Vec n) (betaF x Bm lam t) w|} ≤ Gm)
    (hY : (sample ν n).real {w | ∃ j ∉ T, (t - h0F ν x A Bm lam t κX κY κE κH) - 2 * ω₀ ≤
      column (resample x w) j} ≤ Y)
    -- widths on a good set
    {θ : ℝ} {I : Fin (m + 1) → Finset (Fin n)} {cc u₁ T₀ Ξ ηc lamc lamc' : ℝ}
    (X : CrossData ν F.B x T θ I cc u₁ T₀ Ξ (t - h0F ν x A Bm lam t κX κY κE κH) ηc ω₀ lamc lamc')
    {ε CXD CIC : ℝ} (hε : 0 < ε) {FIL FXD Fdel FIC : RQ n} (gIL : FIL.Good ν) (gXD : FXD.Good ν)
    (gdel : Fdel.Good ν) (gIC : FIC.Good ν) (hCIC : 0 ≤ CIC) (hCXD : 0 ≤ CXD)
    (G : Set (Vec n)) (hGm : MeasurableSet G)
    (mE : Measurable (fun w => F.E₁ (h0F ν x A Bm lam t κX κY κE κH) f₀
      (fun w => liftSum (0 : Vec n) (betaF x Bm lam t) w) (delW ν x c (t - Rs)) w))
    (mD : Measurable (delW ν x c (t - Rs)))
    (hILall : ∀ w, F.IL w ≤ FIL.eval w) (hILi : Integrable F.IL (sample ν n))
    (hXDG : ∀ w ∈ G, F.XD w ≤ CXD + FXD.eval w)
    (hdelG : ∀ w ∈ G, delW ν x c (t - Rs) w ≤ Fdel.eval w)
    (hicG : ∀ w ∈ G, F.icw w ^ 2 ≤ CIC + FIC.eval w)
    (hv : (Em + Edel + C₂ * (1 + Real.log (m + 1 : ℕ)) * h0F ν x A Bm lam t κX κY κE κH ^ 2 +
        L * |h0F ν x A Bm lam t κX κY κE κH|) + Pb +
      ((4 / f₀ * (2 * (F.Xs + (F.Pe + XDm) + F.K₀ * ICm + (|gt lam Bm t| + F.K₀ * F.R₀) * FIL.rqVar ν +
          (F.L₀ + F.K₀ * F.ic₀) * (linm + 2 * Dm / f₀)) + Dm)) / ω₀ + 2 * Gm +
        (crossSum ν F.B x T (betaF x Bm lam t) θ I cc u₁ (t - h0F ν x A Bm lam t κX κY κE κH) ηc ω₀
            lamc lamc' X.Is₁ X.Is₂
            ((E1rq F.Xs F.Pe F.K₀ CIC (|gt lam Bm t| + F.K₀ * F.R₀) (F.L₀ + F.K₀ * F.ic₀)
              (h0F ν x A Bm lam t κX κY κE κH) f₀ CXD (betaF x Bm lam t) ε FIL FXD Fdel FIC).rqVar ν)
            ((sample ν n).real Gᶜ) +
         crossSum ν F.B x T (betaF x Bm lam t) θ I cc u₁ (t - h0F ν x A Bm lam t κX κY κE κH) ηc ω₀
            lamc lamc' X.Is₁ X.Is₂ ((Fdel.smul (8 / f₀)).rqVar ν) ((sample ν n).real Gᶜ)) +
        2 * Y) ≤ v) :
    InnerFactoryDataH ν x b v where
  A := A
  Bm := Bm
  lam := lam
  hl := hP.1
  hcov := hP.2.1
  t := t
  c := c
  f₀ := f₀
  K := C₂ * (1 + Real.log (m + 1 : ℕ))
  R := |h0F ν x A Bm lam t κX κY κE κH|
  L := L
  Em := Em
  Edel := Edel
  S := S
  C := C
  hK := by
    have : (0 : ℝ) ≤ Real.log (m + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
    positivity
  hD := densityLip_of_reg Hreg hP hunit (hGt ▸ hb.1) (hGt ▸ hb.2) _
  hf := hf
  hGt := hGt
  d := d
  k := k
  κX := κX
  κY := κY
  κE := κE
  κH := κH
  hR := le_rfl
  hfull := hfull
  hdel := hdel
  hC := hC
  bad := bad
  Rs := Rs
  kf := kf
  F := F
  hL₀ := hL₀
  hR₀ := hR₀
  hXs := hXs
  hPe := hPe
  hslope := hslope
  hrange := hrange
  slopeR := fun w hw => by
    have hr := hrange w hw
    have h0 : 0 ≤ 2 * (F.E₁ (h0F ν x A Bm lam t κX κY κE κH) f₀
        (fun w => liftSum (0 : Vec n) (betaF x Bm lam t) w) (delW ν x c (t - Rs)) w +
        delW ν x c (t - Rs) w) / f₀ := by
      have := F.E₁_nonneg hf (h₀ := h0F ν x A Bm lam t κX κY κE κH)
        (fun w => liftSum (0 : Vec n) (betaF x Bm lam t) w) (delW ν x c (t - Rs)) hL₀ hXs.le hPe hR₀
        (delW_nonneg ν x c _) w
      have := delW_nonneg ν x c (t - Rs) w
      positivity
    exact (slopes_of_reg Hreg hP hunit (hGt ▸ hb.1) (hGt ▸ hb.2) hf₁ h0
      (by have := abs_nonneg (h0F ν x A Bm lam t κX κY κE κH +
        liftSum (0 : Vec n) (betaF x Bm lam t) w); linarith)).1
  slopeL := fun w hw => by
    have hr := hrange w hw
    have h0 : 0 ≤ 2 * (F.E₁ (h0F ν x A Bm lam t κX κY κE κH) f₀
        (fun w => liftSum (0 : Vec n) (betaF x Bm lam t) w) (delW ν x c (t - Rs)) w +
        delW ν x c (t - Rs) w) / f₀ := by
      have := F.E₁_nonneg hf (h₀ := h0F ν x A Bm lam t κX κY κE κH)
        (fun w => liftSum (0 : Vec n) (betaF x Bm lam t) w) (delW ν x c (t - Rs)) hL₀ hXs.le hPe hR₀
        (delW_nonneg ν x c _) w
      have := delW_nonneg ν x c (t - Rs) w
      positivity
    exact (slopes_of_reg Hreg hP hunit (hGt ▸ hb.1) (hGt ▸ hb.2) hf₁ h0
      (by have := abs_nonneg (h0F ν x A Bm lam t κX κY κE κH +
        liftSum (0 : Vec n) (betaF x Bm lam t) w); linarith)).2
  ω₀ := ω₀
  hω₀ := hω₀
  T := T
  Pb := Pb
  ILm := FIL.rqVar ν
  XDm := XDm
  ICm := ICm
  linm := linm
  Dm := Dm
  Gm := Gm
  X₁ := crossSum ν F.B x T (betaF x Bm lam t) θ I cc u₁ (t - h0F ν x A Bm lam t κX κY κE κH) ηc ω₀
    lamc lamc' X.Is₁ X.Is₂
    ((E1rq F.Xs F.Pe F.K₀ CIC (|gt lam Bm t| + F.K₀ * F.R₀) (F.L₀ + F.K₀ * F.ic₀)
      (h0F ν x A Bm lam t κX κY κE κH) f₀ CXD (betaF x Bm lam t) ε FIL FXD Fdel FIC).rqVar ν)
    ((sample ν n).real Gᶜ)
  X₂ := crossSum ν F.B x T (betaF x Bm lam t) θ I cc u₁ (t - h0F ν x A Bm lam t κX κY κE κH) ηc ω₀
    lamc lamc' X.Is₁ X.Is₂ ((Fdel.smul (8 / f₀)).rqVar ν) ((sample ν n).real Gᶜ)
  Y := Y
  hbad := hbad
  hIL := hILi
  hlin := hlin
  hILm := (integral_mono hILi (RQ.eval_integrable gIL) hILall).trans (RQ.integral_le gIL)
  hXDi := hXDi
  hXDm := hXDm
  hICi := hICi
  hICm := hICm
  hlinm := hlinm
  hDm := hDm
  hG := hG
  hX₁ := hX₁_of_rq F X _ f₀ hf _ _ hε gIL gXD gdel gIC hCIC F.hK₀ hR₀ hL₀ hXs.le hPe hCXD G hGm mE
    (fun w => F.E₁_nonneg hf _ _ hL₀ hXs.le hPe hR₀ (delW_nonneg ν x c _) w)
    (fun w _ => hILall w) hXDG hdelG hicG
  hX₂ := hX₂_of_rq F.weights F.hB X f₀ hf _ _ mD (delW_nonneg ν x c _) gdel G hGm hdelG
  hY := hY
  hv := hv

end Section811
end OrdinaryWildThreeHalves
