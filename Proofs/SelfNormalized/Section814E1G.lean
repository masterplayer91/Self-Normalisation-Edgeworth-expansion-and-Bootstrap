/-
  The retained factory for a general column selector `c` (Section814KeepG): the kept set of the
  inner sieve is `c (resample x w)` (e.g. `keepColumns c₀ y ∩ U`, `U` = columns with no large data
  entry), and the kept columns of Debraj's rule that `c` drops are charged in `extraDel`.
  `retained_fieldG` gives the `retained` bound for Debraj's `retainedFitCDF ν c₀` directly.
-/
import SelfNormalized.Section814KeepG

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- Exceedance mass of the columns kept by `keepColumns c₀` but dropped by the selector `c`. -/
def extraDel {p : ℕ} (ν : ProbabilityMeasure ℝ) (c₀ : ℝ) (c : Rows n p → Finset (Fin p)) (y : Rows n p)
    (s : ℝ) : ℝ :=
  ∑ j ∈ keepColumns c₀ y \ c y, (sample ν n).real {w | s < column (resample y w) j}

theorem extraDel_nonneg {p : ℕ} (ν : ProbabilityMeasure ℝ) (c₀ : ℝ) (c : Rows n p → Finset (Fin p))
    (y : Rows n p) (s : ℝ) : 0 ≤ extraDel ν c₀ c y s :=
  sum_nonneg fun _ _ => measureReal_nonneg

/-- **Bridge** from the general selector to Debraj's retained CDF. -/
theorem retainedFit_vs_G {p : ℕ} (ν : ProbabilityMeasure ℝ) (c₀ : ℝ) (c : Rows n p → Finset (Fin p))
    (y : Rows n p) (s : ℝ) (hsub : c y ⊆ keepColumns c₀ y) :
    |retainedFitCDF ν c₀ y s - retainedG ν c y s| ≤ extraDel ν c₀ c y s := by
  classical
  set μ := sample ν n
  set A := {w : Vec n | ∀ j ∈ keepColumns c₀ y, column (resample y w) j ≤ s}
  set B := {w : Vec n | ∀ j ∈ c y, column (resample y w) j ≤ s}
  have eA : retainedFitCDF ν c₀ y s = μ.real A := by
    unfold retainedFitCDF; congr 1; ext w; simp [A, mem_keep]
  have eB : retainedG ν c y s = μ.real B := rfl
  have hAB : A ⊆ B := fun w hw j hj => hw j (hsub hj)
  have hBA : B ⊆ A ∪ ⋃ j ∈ keepColumns c₀ y \ c y, {w | s < column (resample y w) j} := by
    intro w hw
    by_cases h : w ∈ A
    · exact Or.inl h
    · right
      simp only [A, Set.mem_setOf_eq, not_forall, not_le] at h
      obtain ⟨j, hj, hlt⟩ := h
      have hjc : j ∉ c y := fun hc => by have := hw j hc; linarith
      exact Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hj, hjc⟩) hlt
  rw [eA, eB, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hAB))]
  have := (measureReal_mono (μ := μ) hBA).trans (measureReal_union_le _ _)
  have h2 := measureReal_biUnion_finset_le (μ := μ) (keepColumns c₀ y \ c y)
    (fun j => {w | s < column (resample y w) j})
  unfold extraDel
  linarith

/-- Uniform per-level data for the retained comparison. -/
structure RetainedFactoryG (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (t : ℝ) (k : ℕ)
    (A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : ℝ) (c : Rows n (m + 1) → Finset (Fin (m + 1))) (κE κH : ℝ)
    (bad : Set (Vec n)) (Rs : ℝ) (c₀ : ℝ) where
  B : ℝ
  weights : weightClass ν B
  hB : 0 ≤ B
  hn : 0 < n
  -- (W4) strip data
  cd : ℝ
  u₁ : ℝ
  T₀ : ℝ
  hcd : 0 < cd
  hu₁ : 0 < u₁
  hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
    ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(cd * min (u ^ 2) (u₁ ^ 2)))
  dmax : Fin (m + 1) → ℝ
  hdmax : ∀ j i, dev x i j ^ 2 ≤ dmax j
  hDx : ∀ j, 0 < ∑ i, dev x i j ^ 2
  T : Finset (Fin (m + 1))
  hT : ∀ w ∉ bad, c (resample x w) ⊆ T
  hw : ∀ w ∉ bad, ∀ i, |w i| ≤ B
  hQ : ∀ w ∉ bad, ∀ j, |quadQ (colA x j) w| ≤ 1 / 2
  hLw : ∀ w ∉ bad, ∀ j, |linW (colA x j) w| ≤ Real.sqrt n / 2
  hMpos : ∀ j ∈ T, 0 < 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)
  hM4 : ∀ j ∈ T, 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2) ≤ 1 / 4
  hlev : ∀ s, |s - t| ≤ Rs → 0 < s ∧ ∀ j ∈ T,
    s * Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) ≤ T₀ ∧
    s * Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) * B ≤ 1 ∧
    2 * s ^ 2 * (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) * (B ^ 2 + 1) ≤ 1 / 2
  Xs : ℝ
  hXs : ∀ s, |s - t| ≤ Rs → ∑ j ∈ T, w4Col B s cd
      (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))
      (128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n)
      (u₁ / Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))) ≤ Xs
  -- the other pieces
  Pe : ℝ
  L₀ : ℝ
  K₀ : ℝ
  R₀ : ℝ
  ic₀ : ℝ
  IL : Vec n → ℝ
  hIL : ∀ w, 0 ≤ IL w
  hK₀ : 0 ≤ K₀
  hic₀ : 0 ≤ ic₀
  icw : Vec n → ℝ
  hicw : ∀ w, 0 ≤ icw w
  XD : Vec n → ℝ
  hXD : ∀ w, 0 ≤ XD w
  data : ∀ w ∉ bad, ∀ s, |s - t| ≤ Rs → ∃ H : RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH,
    exactRest ν d (resample x w) s (c (resample x w)) k A H.Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A g j}) + H.blk +
        extraDel ν c₀ c (resample x w) s ≤ Pe + XD w ∧
      H.L ≤ L₀ ∧ H.K ≤ K₀ ∧ H.R ≤ R₀ ∧
      |innerCdG ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t ≤ ic₀ ∧
      |innerCdG ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t ≤ icw w ∧
      innerLinWG ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) w +
        (|highFull ν d (resample x w) t (c (resample x w)) - κH| +
          highTail ν d (resample x w) t (c (resample x w)) k) / gt lam B₀ t ≤ IL w

  hsub : ∀ w, c (resample x w) ⊆ keepColumns c₀ (resample x w)

namespace RetainedFactoryG

variable {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {t : ℝ} {k : ℕ}
  {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ} {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ} {bad : Set (Vec n)}
  {Rs c₀ : ℝ}

/-- The strip at the maximum on good multipliers, by (W4). -/
theorem stripMax_le (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) (w : Vec n)
    (hw : w ∉ bad) (s : ℝ) (hs : |s - t| ≤ Rs) :
    stripMax ν (resample x w) s (c (resample x w)) ≤ F.Xs := by
  obtain ⟨hs0, hj⟩ := F.hlev s hs
  have hT := F.hT w hw
  have h := stripMax_W4_resample ν F.weights F.hB x w s F.T F.hn F.hDx F.dmax F.hdmax hs0 F.hcd
    F.hu₁ (F.hw w hw) (F.hQ w hw) (F.hLw w hw) F.hdampT F.hMpos F.hM4
    (fun j hj' => (hj j hj').1) (fun j hj' => (hj j hj').2.1) (fun j hj' => (hj j hj').2.2)
  have hsub : stripMax ν (resample x w) s (c (resample x w)) ≤
      stripMax ν (resample x w) s F.T := by
    unfold stripMax
    exact sum_le_sum_of_subset_of_nonneg hT fun j _ _ => measureReal_nonneg
  exact hsub.trans (h.trans (F.hXs s hs))

/-- **Per-level error, explicit.** -/
theorem err_le (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) (w : Vec n)
    (hw : w ∉ bad) (s : ℝ) (hs : |s - t| ≤ Rs) :
    ∃ H : RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH,
      H.err + extraDel ν c₀ c (resample x w) s ≤ F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w +
        (F.L₀ + F.K₀ * F.ic₀) * |s - t| := by
  obtain ⟨H, hP, hL, hK, hR, hic, hicw, hIL⟩ := F.data w hw s hs
  refine ⟨H, ?_⟩
  have h0 := H.err_le2
  have hst := F.stripMax_le w hw s hs
  have hd := abs_nonneg (s - t)
  have hKn := H.hK
  have hRn : 0 ≤ H.R := (add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) H.hf.le)).trans H.hR
  have hicn : 0 ≤ |innerCdG ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t :=
    div_nonneg (abs_nonneg _) H.hf.le
  set ic := |innerCdG ν d (resample x w) c lam k B₀ H.Δ t| / gt lam B₀ t
  set IL' := innerLinWG ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) w +
    (|highFull ν d (resample x w) t (c (resample x w)) - κH| +
      highTail ν d (resample x w) t (c (resample x w)) k) / gt lam B₀ t
  have hILw := F.hIL w
  have t1 : H.L * |s - t| ≤ F.L₀ * |s - t| := mul_le_mul_of_nonneg_right hL hd
  have t2 : H.K * (|s - t| + ic) * ic ≤ F.K₀ * F.icw w ^ 2 + F.K₀ * F.ic₀ * |s - t| := by
    have hK0 := F.hK₀
    have e : H.K * (|s - t| + ic) * ic = H.K * ic ^ 2 + H.K * ic * |s - t| := by ring
    rw [e]
    have u1 : H.K * ic ^ 2 ≤ F.K₀ * F.icw w ^ 2 :=
      mul_le_mul hK (pow_le_pow_left₀ hicn hicw 2) (sq_nonneg _) hK0
    have u2 : H.K * ic * |s - t| ≤ F.K₀ * F.ic₀ * |s - t| :=
      mul_le_mul_of_nonneg_right (mul_le_mul hK hic hicn hK0) hd
    linarith
  have t3 : (|gt lam B₀ t| + H.K * H.R) * IL' ≤ (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w := by
    have hg : 0 ≤ |gt lam B₀ t| + H.K * H.R := by positivity
    calc (|gt lam B₀ t| + H.K * H.R) * IL' ≤ (|gt lam B₀ t| + H.K * H.R) * F.IL w :=
          mul_le_mul_of_nonneg_left hIL hg
      _ ≤ (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w := by
          apply mul_le_mul_of_nonneg_right _ hILw
          have : H.K * H.R ≤ F.K₀ * F.R₀ :=
            mul_le_mul hK hR hRn F.hK₀
          linarith
  have e3 : (|gt lam B₀ t| + H.K * H.R) *
      (innerLinWG ν x c t k (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE (gt lam B₀ t) w +
        (|highFull ν d (resample x w) t (c (resample x w)) - κH| +
          highTail ν d (resample x w) t (c (resample x w)) k) / gt lam B₀ t) =
      (|gt lam B₀ t| + H.K * H.R) * IL' := rfl
  have ex : (F.L₀ + F.K₀ * F.ic₀) * |s - t| = F.L₀ * |s - t| + F.K₀ * F.ic₀ * |s - t| := by ring
  have q1 : H.err + extraDel ν c₀ c (resample x w) s ≤ F.Xs + (F.Pe + F.XD w) + H.L * |s - t| + H.K * (|s - t| + ic) * ic +
      (|gt lam B₀ t| + H.K * H.R) * IL' := by
    have hP' : exactRest ν d (resample x w) s (c (resample x w)) k A H.Elift +
        (∑ j ∈ univ.filter (fun j => j ∉ c (resample x w)),
          (standardArray (m + 1)).real {g | s < correlatedObservation A g j}) + H.blk +
        extraDel ν c₀ c (resample x w) s ≤ (F.Pe + F.XD w) := hP
    refine (add_le_add_right h0 (extraDel ν c₀ c (resample x w) s)).trans ?_
    have := add_le_add hst hP'
    linarith only [this]
  linarith only [q1, t1, t2, t3, ex]

/-- The real-variable solve of the self-reference: `err ≤ base + a·u`, `u ≤ r + 2E/f`, `4a ≤ f`,
and `E = 2(base + a·r)`. -/
theorem solve_retained {err base a u r f E : ℝ} (hf : 0 < f) (ha : 0 ≤ a) (hb : 0 ≤ base)
    (hr : 0 ≤ r) (hslope : 4 * a ≤ f) (h : err ≤ base + a * u) (hu : u ≤ r + 2 * E / f)
    (hE : E = 2 * (base + a * r)) : err ≤ E := by
  have hE0 : 0 ≤ E := by rw [hE]; have := mul_nonneg ha hr; linarith
  have h1 : a * u ≤ a * r + a * (2 * E / f) := by
    have := mul_le_mul_of_nonneg_left hu ha; linarith [mul_add a r (2 * E / f)]
  have h2 : a * (2 * E / f) ≤ E / 2 := by
    rw [show a * (2 * E / f) = (2 * a * E) / f by ring, div_le_iff₀ hf]
    nlinarith
  linarith

/-- The explicit retained width. -/
def E₁ (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) (h₀ f₀ : ℝ)
    (lin E₂ : Vec n → ℝ) (w : Vec n) : ℝ :=
  2 * (F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w +
    (F.L₀ + F.K₀ * F.ic₀) * (|h₀ + lin w| + 2 * E₂ w / f₀))

/-- **The `retained` field from a factory.** If the slope condition `4(L₀ + K₀ic₀) ≤ f₀` holds and
the levels stay in range, every level `s` with `|s - t| ≤ |h₀ + lin w| + 2(E₁ + E₂)/f₀` has data whose
error is at most `E₁ w`. -/
theorem retained (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) {h₀ f₀ : ℝ}
    (hf : 0 < f₀) (lin E₂ : Vec n → ℝ) (hL₀ : 0 ≤ F.L₀)
    (hslope : 4 * (F.L₀ + F.K₀ * F.ic₀) ≤ f₀)
    (w : Vec n) (hw : w ∉ bad) (s : ℝ)
    (hbase : 0 ≤ F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w)
    (hE₂ : 0 ≤ E₂ w)
    (hs : |s - t| ≤ |h₀ + lin w| + 2 * (F.E₁ h₀ f₀ lin E₂ w + E₂ w) / f₀)
    (hrange : |h₀ + lin w| + 2 * (F.E₁ h₀ f₀ lin E₂ w + E₂ w) / f₀ ≤ Rs) :
    ∃ H : RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH,
      H.err + extraDel ν c₀ c (resample x w) s ≤ F.E₁ h₀ f₀ lin E₂ w := by
  obtain ⟨H, hH⟩ := F.err_le w hw s (hs.trans hrange)
  refine ⟨H, ?_⟩
  have ha : 0 ≤ F.L₀ + F.K₀ * F.ic₀ := add_nonneg hL₀ (mul_nonneg F.hK₀ F.hic₀)
  have hr : 0 ≤ |h₀ + lin w| + 2 * E₂ w / f₀ :=
    add_nonneg (abs_nonneg _) (div_nonneg (by linarith) hf.le)
  have hs' : |s - t| ≤ (|h₀ + lin w| + 2 * E₂ w / f₀) + 2 * F.E₁ h₀ f₀ lin E₂ w / f₀ := by
    have e : 2 * (F.E₁ h₀ f₀ lin E₂ w + E₂ w) / f₀ =
        2 * E₂ w / f₀ + 2 * F.E₁ h₀ f₀ lin E₂ w / f₀ := by ring
    linarith
  exact solve_retained hf ha hbase hr hslope hH hs' rfl

/-- The two levels of the `retained` field are within `|h₀ + lin w| + 2(E₁ + E₂)/f₀` of `t`. -/
theorem level_dist {t h E f : ℝ} (hE : 0 ≤ E) (hf : 0 < f) {s : ℝ}
    (hs : s ∈ ({t - h + 2 * E / f, t - h - 2 * E / f} : Set ℝ)) : |s - t| ≤ |h| + 2 * E / f := by
  have h0 : 0 ≤ 2 * E / f := div_nonneg (by linarith) hf.le
  rcases hs with rfl | rfl
  · calc |t - h + 2 * E / f - t| = |-h + 2 * E / f| := by ring_nf
      _ ≤ |-h| + |2 * E / f| := abs_add _ _
      _ = |h| + 2 * E / f := by rw [abs_neg, abs_of_nonneg h0]
  · simp only [Set.mem_singleton_iff] at *
    calc |t - h - 2 * E / f - t| = |-h + -(2 * E / f)| := by ring_nf
      _ ≤ |-h| + |-(2 * E / f)| := abs_add _ _
      _ = |h| + 2 * E / f := by rw [abs_neg, abs_neg, abs_of_nonneg h0]

/-- **The `retained` field in the exact shape of `InnerLinData`.** -/
theorem retained_field (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) {f₀ : ℝ}
    (hf : 0 < f₀) (E₂ : Vec n → ℝ) (hL₀ : 0 ≤ F.L₀) (hslope : 4 * (F.L₀ + F.K₀ * F.ic₀) ≤ f₀)
    (hbase : ∀ w ∉ bad,
      0 ≤ F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w)
    (hE₂ : ∀ w ∉ bad, 0 ≤ E₂ w)
    (hrange : ∀ w ∉ bad,
      |linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
          (gt lam B₀ t) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w| +
        2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
          κX κY κE κH (gt lam B₀ t)) f₀
          (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w) E₂ w + E₂ w) / f₀ ≤ Rs) :
    ∀ w ∉ bad, ∀ s ∈ ({t - ((linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t)) +
        liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) +
        2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
          κX κY κE κH (gt lam B₀ t)) f₀
          (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w) E₂ w + E₂ w) / f₀,
      t - ((linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t)) +
        liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) -
        2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
          κX κY κE κH (gt lam B₀ t)) f₀
          (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w) E₂ w + E₂ w) / f₀} : Set ℝ),
    ∃ H : RetainedLinHypG ν d x w s t k A B₀ κX κY lam c κE κH,
      H.err + extraDel ν c₀ c (resample x w) s ≤ F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
          κX κY κE κH (gt lam B₀ t)) f₀
          (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w) E₂ w := by
  intro w hw s hs
  have hEE : 0 ≤ F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a)
      (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t)) f₀
      (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
        (gt lam B₀ t)) w) E₂ w + E₂ w := by
    have ha : 0 ≤ F.L₀ + F.K₀ * F.ic₀ := add_nonneg hL₀ (mul_nonneg F.hK₀ F.hic₀)
    have h1 := hbase w hw
    have h2 := hE₂ w hw
    have h3 : 0 ≤ (F.L₀ + F.K₀ * F.ic₀) * (|linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
        liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w| +
        2 * E₂ w / f₀) :=
      mul_nonneg ha (add_nonneg (abs_nonneg _) (div_nonneg (by linarith) hf.le))
    unfold E₁
    linarith
  exact F.retained hf _ E₂ hL₀ hslope w hw s (hbase w hw) (hE₂ w hw)
    (level_dist hEE hf hs) (hrange w hw)

/-- **The `retained` bound for Debraj's retained CDF** from a general-selector factory. -/
theorem retained_boundG (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) {f₀ : ℝ}
    (hf : 0 < f₀) (E₂ : Vec n → ℝ) (hL₀ : 0 ≤ F.L₀) (hslope : 4 * (F.L₀ + F.K₀ * F.ic₀) ≤ f₀)
    (hbase : ∀ w ∉ bad,
      0 ≤ F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + (|gt lam B₀ t| + F.K₀ * F.R₀) * F.IL w)
    (hE₂ : ∀ w ∉ bad, 0 ≤ E₂ w)
    (hrange : ∀ w ∉ bad,
      |linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH
          (gt lam B₀ t) + liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w| +
        2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
          κX κY κE κH (gt lam B₀ t)) f₀
          (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w) E₂ w + E₂ w) / f₀ ≤ Rs) :
    ∀ w ∉ bad, ∀ s ∈ ({t - ((linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t)) +
        liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) +
        2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
          κX κY κE κH (gt lam B₀ t)) f₀
          (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w) E₂ w + E₂ w) / f₀,
      t - ((linH0d ν x (fun j l => ∑ a, A j a * A l a)
        (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t)) +
        liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w) -
        2 * (F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
          κX κY κE κH (gt lam B₀ t)) f₀
          (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w) E₂ w + E₂ w) / f₀} : Set ℝ),
      |retainedFitCDF ν c₀ (resample x w) s -
        gaussianMaxCDF A (s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w))| ≤
      F.E₁ (linH0d ν x (fun j l => ∑ a, A j a * A l a) (hessE lam (-(t • ones (m + 1))) B₀)
          κX κY κE κH (gt lam B₀ t)) f₀
          (fun w => liftSum (0 : Vec n) (linBeta x (hessE lam (-(t • ones (m + 1))) B₀)
            (gt lam B₀ t)) w) E₂ w := by
  intro w hw s hs
  obtain ⟨H, hH⟩ := F.retained_field hf E₂ hL₀ hslope hbase hE₂ hrange w hw s hs
  have h1 := H.bound
  have h2 := retainedFit_vs_G ν c₀ c (resample x w) s (F.hsub w)
  have := abs_sub_le (retainedFitCDF ν c₀ (resample x w) s) (retainedG ν c (resample x w) s)
    (gaussianMaxCDF A (s + (linH0d ν x (fun j l => ∑ a, A j a * A l a)
          (hessE lam (-(t • ones (m + 1))) B₀) κX κY κE κH (gt lam B₀ t) +
          liftSum 0 (linBeta x (hessE lam (-(t • ones (m + 1))) B₀) (gt lam B₀ t)) w)))
  linarith

end RetainedFactoryG

end Section811
end OrdinaryWildThreeHalves
