/-
  The retained error `E₁` of a factory as a bundled row-quadratic width on good weights.
-/
import SelfNormalized.Section814XRQ

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- Bundled width of `8 E₁ / f₀` from widths of `IL`, `XD` and `E₂`. -/
def E1rq (Xs Pe K₀ CIC γ a h₀ f₀ CXD : ℝ) (β : Vec n) (ε : ℝ) (FIL FXD Fdel FIC : RQ n) : RQ n :=
  (((((RQ.const (16 / f₀ * (Xs + Pe + K₀ * CIC + a * |h₀| + CXD))).add
    (FIL.smul (16 / f₀ * γ))).add (FXD.smul (16 / f₀))).add
    ((absRQ (lsRow β) ε).smul (16 / f₀ * a))).add (Fdel.smul (32 / f₀ ^ 2 * a))).add
    (FIC.smul (16 / f₀ * K₀))

theorem E1rq_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    {Xs Pe K₀ CIC γ a h₀ f₀ CXD : ℝ} (β : Vec n) {ε : ℝ} (hε : 0 < ε) {FIL FXD Fdel FIC : RQ n}
    (hIL : FIL.Good ν) (hXD : FXD.Good ν) (hdel : Fdel.Good ν) (hIC : FIC.Good ν) (hK₀ : 0 ≤ K₀)
    (hf : 0 < f₀) (hγ : 0 ≤ γ)
    (ha : 0 ≤ a) (h0 : 0 ≤ Xs + Pe + K₀ * CIC + a * |h₀| + CXD) :
    (E1rq Xs Pe K₀ CIC γ a h₀ f₀ CXD β ε FIL FXD Fdel FIC).Good ν := by
  unfold E1rq
  exact (((((RQ.good_const ν (by positivity)).add (hIL.smul (by positivity))).add
    (hXD.smul (by positivity))).add ((absRQ_lsRow_good weights β hε).smul (by positivity))).add
    (hdel.smul (by positivity))).add (hIC.smul (by positivity))

theorem E1rq_rqVar (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hn : 0 < n)
    {Xs Pe K₀ CIC γ a h₀ f₀ CXD : ℝ} (β : Vec n) {ε : ℝ} (hε : 0 < ε) {FIL FXD Fdel FIC : RQ n}
    (hIL : FIL.Good ν) (hXD : FXD.Good ν) (hdel : Fdel.Good ν) (hIC : FIC.Good ν) (hK₀ : 0 ≤ K₀)
    (hf : 0 < f₀) (hγ : 0 ≤ γ)
    (ha : 0 ≤ a) (h0 : 0 ≤ Xs + Pe + K₀ * CIC + a * |h₀| + CXD) :
    (E1rq Xs Pe K₀ CIC γ a h₀ f₀ CXD β ε FIL FXD Fdel FIC).rqVar ν =
      16 / f₀ * (Xs + Pe + K₀ * CIC + a * |h₀| + CXD) + 16 / f₀ * γ * FIL.rqVar ν +
        16 / f₀ * FXD.rqVar ν + 16 / f₀ * a * (absRQ (lsRow β) ε).rqVar ν +
        32 / f₀ ^ 2 * a * Fdel.rqVar ν + 16 / f₀ * K₀ * FIC.rqVar ν := by
  have gc := RQ.good_const ν (n := n) (by positivity : (0:ℝ) ≤ 16 / f₀ * (Xs + Pe + K₀ * CIC + a * |h₀| + CXD))
  have g1 := hIL.smul (by positivity : (0:ℝ) ≤ 16 / f₀ * γ)
  have g2 := hXD.smul (by positivity : (0:ℝ) ≤ 16 / f₀)
  have g3 := (absRQ_lsRow_good weights β hε).smul (by positivity : (0:ℝ) ≤ 16 / f₀ * a)
  have g4 := hdel.smul (by positivity : (0:ℝ) ≤ 32 / f₀ ^ 2 * a)
  have g5 := hIC.smul (by positivity : (0:ℝ) ≤ 16 / f₀ * K₀)
  unfold E1rq
  rw [RQ.rqVar_add ν ((((gc.add g1).add g2).add g3).add g4) g5,
    RQ.rqVar_add ν (((gc.add g1).add g2).add g3) g4, RQ.rqVar_add ν ((gc.add g1).add g2) g3,
    RQ.rqVar_add ν (gc.add g1) g2, RQ.rqVar_add ν gc g1, RQ.rqVar_const ν hn,
    RQ.rqVar_smul ν _ (by positivity), RQ.rqVar_smul ν _ (by positivity),
    RQ.rqVar_smul ν _ (by positivity), RQ.rqVar_smul ν _ (by positivity),
    RQ.rqVar_smul ν _ (by positivity)]


/-- Width of a squared row sum. -/
def sqRQ (f : Fin n → ℝ → ℝ) : RQ n := RQ.mk' (fun _ _ => 0) (fun (_ : Unit) i y => f i y)

theorem sqRQ_eval (f : Fin n → ℝ → ℝ) (w : Vec n) : (sqRQ f).eval w = (∑ i, f i (w i)) ^ 2 := by
  unfold sqRQ; rw [RQ.eval_mk']; unfold rqFull; simp

theorem sqRQ_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) : (sqRQ f).Good ν :=
  RQ.good_of_cont weights _ (fun i => continuous_const) (fun k i => hf i) (fun i y => le_refl _)

/-- Width of the weight-random second-order shift `(h₀ + lin)² + 3R₀·IL`. -/
def icRQ (β : Vec n) (R₀ : ℝ) (FIL : RQ n) : RQ n :=
  ((sqRQ (lsRow β)).smul 2).add (FIL.smul (3 * R₀))

theorem icRQ_good {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (β : Vec n)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {FIL : RQ n} (hIL : FIL.Good ν) : (icRQ β R₀ FIL).Good ν :=
  ((sqRQ_good weights _ (fun i => by unfold lsRow; fun_prop)).smul (by norm_num)).add
    (hIL.smul (by positivity))

/-- **`icw² ≤ 2h₀² + icRQ` on good weights.** -/
theorem icw_sq_le_rq (h₀ : ℝ) (β : Vec n) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (IL : Vec n → ℝ)
    (hIL0 : ∀ w, 0 ≤ IL w) {FIL : RQ n} (G : Set (Vec n)) (hIL : ∀ w ∈ G, IL w ≤ FIL.eval w)
    (w : Vec n) (hw : w ∈ G) :
    Real.sqrt ((h₀ + liftSum 0 β w) ^ 2 + 3 * R₀ * IL w) ^ 2 ≤ 2 * h₀ ^ 2 + (icRQ β R₀ FIL).eval w := by
  have h0 : 0 ≤ (h₀ + liftSum 0 β w) ^ 2 + 3 * R₀ * IL w := by have := hIL0 w; positivity
  rw [Real.sq_sqrt h0]
  unfold icRQ
  rw [RQ.eval_add, RQ.eval_smul (by norm_num), RQ.eval_smul (by positivity), sqRQ_eval,
    ← liftSum_zero_rows]
  have h1 : (h₀ + liftSum 0 β w) ^ 2 ≤ 2 * h₀ ^ 2 + 2 * liftSum 0 β w ^ 2 := by
    nlinarith [sq_nonneg (h₀ - liftSum 0 β w)]
  have h2 : 3 * R₀ * IL w ≤ 3 * R₀ * FIL.eval w :=
    mul_le_mul_of_nonneg_left (hIL w hw) (by positivity)
  linarith

/-- **`8E₁/f₀ ≤ E1rq` on good weights.** -/
theorem E1_le_rq {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {t : ℝ} {k : ℕ}
    {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ}
    {c : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ} {bad : Set (Vec n)} {Rs c₀ : ℝ}
    (F : RetainedFactoryG ν d x t k A B₀ κX κY lam c κE κH bad Rs c₀) (h₀ f₀ : ℝ) (hf : 0 < f₀)
    (β : Vec n) (E₂ : Vec n → ℝ) {ε CXD : ℝ} (hε : 0 < ε) {FIL FXD Fdel FIC : RQ n} {CIC : ℝ}
    (hK₀ : 0 ≤ F.K₀) (hR₀ : 0 ≤ F.R₀) (hL₀ : 0 ≤ F.L₀) (G : Set (Vec n))
    (hIL : ∀ w ∈ G, F.IL w ≤ FIL.eval w) (hXD : ∀ w ∈ G, F.XD w ≤ CXD + FXD.eval w)
    (hdel : ∀ w ∈ G, E₂ w ≤ Fdel.eval w) (hic : ∀ w ∈ G, F.icw w ^ 2 ≤ CIC + FIC.eval w)
    (w : Vec n) (hw : w ∈ G) :
    2 * (2 * (2 * F.E₁ h₀ f₀ (fun w => liftSum (0 : Vec n) β w) E₂ w / f₀)) ≤
      (E1rq F.Xs F.Pe F.K₀ CIC (|gt lam B₀ t| + F.K₀ * F.R₀) (F.L₀ + F.K₀ * F.ic₀) h₀ f₀ CXD
        β ε FIL FXD Fdel FIC).eval w := by
  have hγ : 0 ≤ |gt lam B₀ t| + F.K₀ * F.R₀ := by have := mul_nonneg hK₀ hR₀; positivity
  have ha : 0 ≤ F.L₀ + F.K₀ * F.ic₀ := add_nonneg hL₀ (mul_nonneg hK₀ F.hic₀)
  unfold E1rq
  rw [RQ.eval_add, RQ.eval_add, RQ.eval_add, RQ.eval_add, RQ.eval_add, RQ.eval_const F.hn,
    RQ.eval_smul (by positivity), RQ.eval_smul (by positivity), RQ.eval_smul (by positivity),
    RQ.eval_smul (by positivity), RQ.eval_smul (by positivity)]
  unfold RetainedFactoryG.E₁
  have h1 := hIL w hw
  have h2 := hXD w hw
  have h3 := hdel w hw
  have h5 : F.K₀ * F.icw w ^ 2 ≤ F.K₀ * CIC + F.K₀ * FIC.eval w := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hic w hw) hK₀
  have h4 : |h₀ + liftSum 0 β w| ≤ |h₀| + (absRQ (lsRow β) ε).eval w := by
    have := lin_le_rq F.hn h₀ β hε w
    rwa [RQ.eval_const F.hn] at this
  set γ := |gt lam B₀ t| + F.K₀ * F.R₀
  set a := F.L₀ + F.K₀ * F.ic₀
  clear_value γ a
  have hf' : 0 < f₀ := hf
  have k1 : γ * F.IL w ≤ γ * FIL.eval w := mul_le_mul_of_nonneg_left h1 hγ
  have k2 : a * (|h₀ + liftSum 0 β w| + 2 * E₂ w / f₀) ≤
      a * (|h₀| + (absRQ (lsRow β) ε).eval w + 2 * Fdel.eval w / f₀) := by
    refine mul_le_mul_of_nonneg_left ?_ ha
    have : 2 * E₂ w / f₀ ≤ 2 * Fdel.eval w / f₀ := by
      apply div_le_div_of_nonneg_right _ hf.le; linarith
    linarith
  have key : 2 * (F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + γ * F.IL w +
      a * (|h₀ + liftSum 0 β w| + 2 * E₂ w / f₀)) ≤
      2 * (F.Xs + F.Pe + F.K₀ * CIC + a * |h₀| + CXD) + 2 * γ * FIL.eval w +
        2 * FXD.eval w + 2 * a * (absRQ (lsRow β) ε).eval w + 4 * a * Fdel.eval w / f₀ +
        2 * (F.K₀ * FIC.eval w) := by
    have : a * (|h₀| + (absRQ (lsRow β) ε).eval w + 2 * Fdel.eval w / f₀) =
      a * |h₀| + a * (absRQ (lsRow β) ε).eval w + 2 * a * Fdel.eval w / f₀ := by ring
    have hXD2 : F.XD w ≤ CXD + FXD.eval w := h2
    have hk2 := k2
    rw [this] at hk2
    have e4 : 4 * a * Fdel.eval w / f₀ = 2 * (2 * a * Fdel.eval w / f₀) := by ring
    rw [e4]
    linarith [k1, hk2, hXD2, h5]
  have e : 2 * (2 * (2 * (2 * (F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + γ * F.IL w +
      a * (|h₀ + liftSum 0 β w| + 2 * E₂ w / f₀))) / f₀)) =
      4 / f₀ * (2 * (F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + γ * F.IL w +
      a * (|h₀ + liftSum 0 β w| + 2 * E₂ w / f₀))) * 2 := by ring
  rw [e]
  have hc : 0 ≤ 8 / f₀ := by positivity
  have := mul_le_mul_of_nonneg_left key hc
  have e2 : 16 / f₀ * (F.Xs + F.Pe + F.K₀ * CIC + a * |h₀| + CXD) + 16 / f₀ * γ * FIL.eval w +
      16 / f₀ * FXD.eval w + 16 / f₀ * a * (absRQ (lsRow β) ε).eval w +
      32 / f₀ ^ 2 * a * Fdel.eval w + 16 / f₀ * F.K₀ * FIC.eval w =
      8 / f₀ * (2 * (F.Xs + F.Pe + F.K₀ * CIC + a * |h₀| + CXD) + 2 * γ * FIL.eval w +
        2 * FXD.eval w + 2 * a * (absRQ (lsRow β) ε).eval w + 4 * a * Fdel.eval w / f₀ +
        2 * (F.K₀ * FIC.eval w)) := by
    field_simp; ring
  have e3 : 4 / f₀ * (2 * (F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + γ * F.IL w +
      a * (|h₀ + liftSum 0 β w| + 2 * E₂ w / f₀))) * 2 =
      8 / f₀ * (2 * (F.Xs + (F.Pe + F.XD w) + F.K₀ * F.icw w ^ 2 + γ * F.IL w +
      a * (|h₀ + liftSum 0 β w| + 2 * E₂ w / f₀))) := by ring
  rw [e3]
  linarith

end Section811
end OrdinaryWildThreeHalves
