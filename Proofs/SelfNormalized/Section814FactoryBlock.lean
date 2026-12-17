/-
  The retained factory built from the blockwise inner hypotheses. The data field is discharged by
  `ofBlock_data_le`, with `Pe` deterministic and the mean channel `blockXD + XDe`. What remains as
  hypotheses are data facts on good multipliers (kept-entry correlation bound, the strip-free rest
  with the sample factor) and the scalar linearization constants.
-/
import SelfNormalized.Section814RetainedData
import SelfNormalized.Section814ICW

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- Linearization constants of one level (the scalar part of `RetainedLinHypG`). -/
structure LinConsts (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (w : Vec n) (s t : ℝ)
    (k : ℕ) (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : ℝ)
    (c : Rows n (m + 1) → Finset (Fin (m + 1))) (κE κH : ℝ) where
  L : ℝ
  K : ℝ
  R : ℝ
  hK : 0 ≤ K
  hD : DensityLip lam B₀ t K R
  hf : 0 < gt lam B₀ t
  hR : |s - t| + |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| /
      gt lam B₀ t ≤ R
  hC : |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) s -
      innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| ≤ L * |s - t|
  he : ∀ j, |eW x w j j| ≤ 1 / 2
  h1 : |s + innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t /
      gt lam B₀ t - t| ≤ R
  h2 : |s + (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
      κX κY κE κH (gt lam B₀ t) + liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
        (gt lam B₀ t)) w) - t| ≤ R


theorem blockXD_nonneg {p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (c : Rows n p → Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) (T : Finset (Fin p))
    (s₀ s₁ : ℝ) (w : Vec n) {E ω Cb : ℝ} (hE : 0 ≤ E) (hω : 0 ≤ ω) (hCb : 0 ≤ Cb) :
    0 ≤ blockXD ν x c A T s₀ s₁ E ω Cb w := by
  unfold blockXD
  have h8 : (0 : ℝ) ≤ 8 * Cb := by positivity
  have h16 : (0 : ℝ) ≤ 16 * Cb := by positivity
  have h1 : 0 ≤ ∑ d ∈ univ.filter (fun d => d ∉ c (resample x w)), delPrice A s₀ E ω Cb d :=
    Finset.sum_nonneg fun d _ => add_nonneg measureReal_nonneg
      (mul_nonneg (mul_nonneg hE hω) (blockSum_nonneg A h8 _))
  have h2 : 0 ≤ ∑ j ∈ T, ∑ l ∈ T, qEntry ν (resample x w) A s₁ j l * pairW A s₀ (16 * Cb) j l :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (qEntry_nonneg ν _ A s₁ j l) (pairW_nonneg A h16 j l)
  have := mul_nonneg (sq_nonneg ω) h2
  linarith

theorem EW_nonneg (ν : ProbabilityMeasure ℝ) {s₁ : ℝ} (hs : 0 ≤ s₁) : 0 ≤ EW ν s₁ := by
  unfold EW; positivity

theorem omegaW_nonneg {κ K s₁ : ℝ} (kp : 0 < κ) (hs : 0 ≤ s₁) : 0 ≤ omegaW κ K s₁ := by
  unfold omegaW; positivity

/-- **The retained factory from the blockwise inner hypotheses.** -/
def RetainedFactoryG.ofBlock {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {t : ℝ}
    {k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ}
    {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ} {bad : Set (Vec n)} {Rs c₀ : ℝ}
    -- strip fields
    (B : ℝ) (weights : weightClass ν B) (hB : 0 ≤ B) (hn : 0 < n) (cd u₁ T₀ : ℝ) (hcd : 0 < cd)
    (hu₁ : 0 < u₁)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(cd * min (u ^ 2) (u₁ ^ 2))))
    (dmax : Fin (m + 1) → ℝ) (hdmax : ∀ j i, dev x i j ^ 2 ≤ dmax j)
    (hDx : ∀ j, 0 < ∑ i, dev x i j ^ 2) (T : Finset (Fin (m + 1)))
    (hT : ∀ w ∉ bad, c (resample x w) ⊆ T) (hw : ∀ w ∉ bad, ∀ i, |w i| ≤ B)
    (hQ : ∀ w ∉ bad, ∀ j, |quadQ (colA x j) w| ≤ 1 / 2)
    (hLw : ∀ w ∉ bad, ∀ j, |linW (colA x j) w| ≤ Real.sqrt n / 2)
    (hMpos : ∀ j ∈ T, 0 < 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))
    (hM4 : ∀ j ∈ T, 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2) ≤ 1 / 4)
    (hlev : ∀ s, |s - t| ≤ Rs → 0 < s ∧ ∀ j ∈ T,
      s * Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) ≤ T₀ ∧
      s * Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) * B ≤ 1 ∧
      2 * s ^ 2 * (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) * (B ^ 2 + 1) ≤ 1 / 2)
    (Xs : ℝ)
    (hXs : ∀ s, |s - t| ≤ Rs → ∑ j ∈ T, w4Col B s cd
      (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))
      (128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n)
      (u₁ / Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))) ≤ Xs)
    (L₀ K₀ R₀ ic₀ : ℝ) (IL : Vec n → ℝ) (hIL : ∀ w, 0 ≤ IL w) (hK₀ : 0 ≤ K₀) (hic₀ : 0 ≤ ic₀)
    (hsub : ∀ w, c (resample x w) ⊆ keepColumns c₀ (resample x w))
    -- block data
    {P : ProbabilityMeasure (Vec (m + 1))} {M κ K' : ℝ} (dcl : dataClass P M κ K')
    (kp : 0 < κ) (K'p : 0 < K')
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (hunit : ∀ j, ∑ l, A j l ^ 2 = 1)
    {κP KP c₀' Cb : ℝ} (hD1 : BlockD4First κP KP Cb) (hD2 : BlockD4Second κP KP c₀' Cb)
    (hCb : 0 ≤ Cb) (hP : PopFactor κP KP A B₀ lam)
    {εc M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ j ∈ T, 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2) ≤ M₁)
    (hεc : 0 ≤ εc)
    (hεE : epsW ν εc (t + Rs) M₁ ≤ EW ν (t + Rs))
    (hc : ((k + 1 : ℕ) : ℝ) ^ 2 * epsW ν εc (t + Rs) M₁ *
      (omegaW κ K' (t + Rs) * (1 + ((k + 1 : ℕ) : ℝ))) ≤ c₀')
    (hs₁ : 0 ≤ t + Rs)
    (hσp : 0 < (∫ w, w ^ 4 ∂(ν : Measure ℝ)) - 1 - (∫ w, w ^ 3 ∂(ν : Measure ℝ)) ^ 2)
    {Kq z η : ℝ}
    (hspec : ∀ u : Fin (m + 1) → ℝ, ∑ l, (∑ j, u j * A j l) ^ 2 ≤ Kq * ∑ j, u j ^ 2)
    (Kqp : 0 < Kq) (zp : 0 < z) (hz : 8 * Cb ≤ z) (ep : 0 < η)
    (central : η ≤ (standardArray (m + 1)).real
      {g | ∀ j, correlatedObservation A g j ≤ t - Rs})
    -- per good multiplier and level
    (hcorr : ∀ w ∉ bad, ∀ j ∈ c (resample x w), ∀ l ∈ c (resample x w),
      |corrS (resample x w) j l - ∑ a, A j a * A l a| ≤ εc)
    (Prest : ℝ)
    (hrest : ∀ w ∉ bad, ∀ s, |s - t| ≤ Rs → ∀ A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      (∀ j l, ∑ a, A' j a * A' l a = liftCovG ν (resample x w) s j l) →
      exactRest ν d (resample x w) s (c (resample x w)) k A' (liftErrC ν d (resample x w) s) ≤ Prest)
    (XDe : Vec n → ℝ) (hXDe : ∀ w, 0 ≤ XDe w)
    (hext : ∀ w, extraDel ν c₀ c (resample x w) (t - Rs) ≤ XDe w)
    (lin : ∀ w ∉ bad, ∀ s, |s - t| ≤ Rs → LinConsts ν d x w s t k A B₀ κX κY lam c κE κH)
    (hlin : ∀ w (hw : w ∉ bad) s (hs : |s - t| ≤ Rs),
      (lin w hw s hs).L ≤ L₀ ∧ (lin w hw s hs).K ≤ K₀ ∧ (lin w hw s hs).R ≤ R₀)
    (hic : ∀ w ∉ bad,
      |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| / gt lam B₀ t ≤ ic₀)
    (hILb : ∀ w ∉ bad,
      innerLinWG ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) w +
        (|highFull ν d (resample x w) t (c (resample x w)) - κH| +
          highTail ν d (resample x w) t (c (resample x w)) k) / gt lam B₀ t ≤ IL w) :
    RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀ where
  B := B
  weights := weights
  hB := hB
  hn := hn
  cd := cd
  u₁ := u₁
  T₀ := T₀
  hcd := hcd
  hu₁ := hu₁
  hdampT := hdampT
  dmax := dmax
  hdmax := hdmax
  hDx := hDx
  T := T
  hT := hT
  hw := hw
  hQ := hQ
  hLw := hLw
  hMpos := hMpos
  hM4 := hM4
  hlev := hlev
  Xs := Xs
  hXs := hXs
  Pe := Prest + 2 * (mgfPrice Kq z η / z ^ (k + 1)) +
    epsW ν εc (t + Rs) M₁ * omegaW κ K' (t + Rs) *
      (2 * ((8 * Cb / z) ^ (k + 1) * mgfPrice Kq z η))
  L₀ := L₀
  K₀ := K₀
  R₀ := R₀
  ic₀ := ic₀
  IL := IL
  hIL := hIL
  hK₀ := hK₀
  hic₀ := hic₀
  icw := fun w => Real.sqrt ((linH0d ν x (fun j l => ∑ a, A j a * A l a)
      (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
      liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) ^ 2 + 3 * R₀ * IL w)
  hicw := fun w => Real.sqrt_nonneg _
  XD := fun w => blockXD ν x c A T (t - Rs) (t + Rs) (EW ν (t + Rs)) (omegaW κ K' (t + Rs)) Cb w +
    XDe w
  hXD := fun w => add_nonneg (blockXD_nonneg ν x c A T (t - Rs) (t + Rs) w
    (EW_nonneg ν hs₁) (omegaW_nonneg kp hs₁) hCb) (hXDe w)
  data := fun w hwb s hs => by
    have hs' := abs_le.1 hs
    have hs0 := (hlev s hs).1
    have hDv : ∀ j, 0 < ∑ i, dev (resample x w) i j ^ 2 := fun j =>
      lt_of_lt_of_le (by have := hDx j; positivity)
        (resample_norm_good x j hn (hDx j) w (hQ w hwb j) (hLw w hwb j))
    have hM : ∀ j ∈ c (resample x w), ∀ i, colA (resample x w) j i ^ 2 ≤ M₁ := fun j hj i => by
      have hD4 : 0 < (∑ i, dev x i j ^ 2) / 4 := by have := hDx j; positivity
      have h := colA_resample_sq_le x w j hn (hw w hwb) (hdmax j) hD4
        (resample_norm_good x j hn (hDx j) w (hQ w hwb j) (hLw w hwb j)) i
      have e : 4 * B ^ 2 * dmax j / ((∑ i, dev x i j ^ 2) / 4) =
          16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2) := by
        have := (hDx j).ne'; field_simp; ring
      rw [e] at h
      exact h.trans (hM₁ j (hT w hwb hj))
    obtain ⟨hΔS, hΔE, hW0, hW⟩ := block_inputs (s₁ := t + Rs) dcl kp K'p ν (resample x w) A fac hunit
      (c (resample x w)) hDv hM₁0 hM (hcorr w hwb) hs0.le (by linarith)
    have hQ0 : ∀ j, 0 < Q0 x j j := fun j => by
      have := hDx j; unfold Q0; simpa [sq] using this
    have hε : 0 ≤ epsW ν εc (t + Rs) M₁ := by unfold epsW; positivity
    have hω : 0 ≤ omegaW κ K' (t + Rs) := omegaW_nonneg kp hs₁
    have hA' := Classical.choose_spec (lift_factor_exists weights (resample x w) s)
    have hdiag := hdiag_of_factor ν (resample x w) s hσp hDv _ hA'
    let Lc := lin w hwb s hs
    have hicw : |innerCdG ν d (resample x w) c lam k B₀ (liftDelta ν (resample x w) A) t| /
        gt lam B₀ t ≤ Real.sqrt ((linH0d ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) ^ 2 +
          3 * R₀ * IL w) := by
      have hl := ic_le_lin_IL ν d x c lam t k A B₀ κX κY κE κH Lc.hf w hn hQ0 Lc.he
      refine ic_le_sqrt (div_nonneg (abs_nonneg _) Lc.hf.le)
        (hl.trans (add_le_add_left (le_max_left _ 0) _)) Lc.hR ?_ (le_max_right _ 0)
        (max_le (hILb w hwb) (hIL w)) (hlin w hwb s hs).2.2
      have := Lc.h2
      rwa [show s + (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
        κX κY κE κH (gt lam B₀ t) + liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
        (gt lam B₀ t)) w) - t = s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) + liftSum 0
        (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) - t from rfl] at this
    refine ⟨RetainedLinHypG.ofBlock hD1 hD2 hCb hε hεE hω hP _ hA' hdiag hΔS hΔE hW0 hW hc
      Lc.L Lc.K Lc.R Lc.hK hn hDv hs0.le hσp.le Lc.hD Lc.hf Lc.hR Lc.hC hQ0 Lc.he Lc.h1 Lc.h2,
      ?_, (hlin w hwb s hs).1, (hlin w hwb s hs).2.1, (hlin w hwb s hs).2.2, hic w hwb, hicw, hILb w hwb⟩
    exact ofBlock_data_le hD1 hD2 hCb hε hεE hω hP _ hA' hdiag hΔS hΔE hW0 hW hc
      Lc.L Lc.K Lc.R Lc.hK hn hDv hs0.le hσp.le Lc.hD Lc.hf Lc.hR Lc.hC hQ0 Lc.he Lc.h1 Lc.h2
      (by linarith) (by linarith) T (hT w hwb) hunit hspec Kqp zp hz ep central
      (hrest w hwb s hs _ hA') c₀ (hext w)
  hsub := hsub

end Section811
end OrdinaryWildThreeHalves
