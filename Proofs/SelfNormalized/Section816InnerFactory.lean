/-
  Positive-level retained factory on the bounded surrogate. All weight,
  variance, correlation, leverage, tilt, and linearly shifted radius fields
  use the choices in InnerCuts. The strip sum, exact remainder, derivative
  and correction size bounds are explicit remaining inputs.
-/
import SelfNormalized.Section816InnerGate
import SelfNormalized.Section816InnerRank
import SelfNormalized.Section814LinWire
import SelfNormalized.Section814BlockInner

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
namespace InnerCuts
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ} [NeZero n] {ν : ProbabilityMeasure ℝ}
  {P : ProbabilityMeasure (Vec (m + 1))} {B C h M κ K M₆ : ℝ}
  (R : InnerCuts ν B C h) {x : Rows n (m + 1)}

def corrTol (n p : ℕ) (M₆ : ℝ) : ℝ :=
  min 2 (4 * ((h + 4 * M₆ / R.τ n p ^ 4) + (h + M₆ / R.τ n p ^ 5) ^ 2) +
    4 * (h / 2 + (10 * Real.sqrt (logSize n p) / Real.sqrt n) ^ 2))

def stripCap (n p : ℕ) : ℝ := 16 * B ^ 2 * R.leverage n p

def stripCost (x : Rows n (m + 1)) (s : ℝ) : ℝ :=
  ∑ j ∈ unmarkedSel R.cutoff x, w4Col B s R.c (R.stripM x j)
    (128 * B ^ 4 * (∑ i, dev (R.parent x) i j ^ 4) /
      (∑ i, dev (R.parent x) i j ^ 2) ^ 2 + 8 / n)
    (R.u / Real.sqrt (R.stripM x j))

def sieve (c₀ : ℝ) (x : Rows n (m + 1)) := kfSel c₀ R.cutoff x

def boot (x : Rows n (m + 1)) (w : Vec n) := resample (R.parent x) w

def correction (d k : ℕ) (A B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (lam c₀ : ℝ) (x : Rows n (m + 1)) (w : Vec n) (s : ℝ) : ℝ :=
  innerCdG ν d (R.boot x w) (R.sieve c₀ x) lam k B₀ (liftDelta ν (R.boot x w) A) s

def linError (d k : ℕ) (B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (lam t c₀ κE κH : ℝ) (x : Rows n (m + 1)) (w : Vec n) : ℝ :=
  max 0 (innerLinWG ν (R.parent x) (R.sieve c₀ x) t k (hessE lam (-(t • ones (m + 1))) B₀)
    κX κY κE (gt lam B₀ t) w +
    (|highFull ν d (R.boot x w) t (R.sieve c₀ x (R.boot x w)) - κH| +
      highTail ν d (R.boot x w) t (R.sieve c₀ x (R.boot x w)) k) / gt lam B₀ t)

private theorem epsW_control {s ε U : ℝ} (ν : ProbabilityMeasure ℝ)
    (hs : 0 ≤ s) (hε : ε ≤ 2) (hu : U ≤ 1) : epsW ν ε s U ≤ EW ν s := by
  have ht : Real.sqrt U ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  unfold epsW EW
  refine add_le_add hε (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_right (by positivity) ht
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hu) (by norm_num))
      (abs_nonneg _)

set_option maxHeartbeats 1600000 in
/-- Instantiation for the positive window. A smaller weight event may be
used to enforce the four remaining estimates. -/
def factory (data : dataClass6 P M κ K M₆) (kp : 0 < κ) (Kp : 0 < K)
    (hs : R.threshold M M₆ * logSize n (m + 1) ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    {t Rs lam κE κH c₀ : ℝ} (hr : 0 ≤ Rs) (ht : 0 < t - Rs)
    (hu : t + Rs ≤ C * Real.sqrt (logSize n (m + 1)))
    {d k : ℕ} {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j)
    (pop : PopFactor κ K A B₀ lam)
    {η c C₂ r₀ : ℝ} (reg : GaussMaxRegular κ K η c C₂ r₀)
    (hc : 0 < c) (hC₂ : 0 ≤ C₂) (hr₀ : 0 < r₀)
    (hcentral : gaussianMaxCDF A t ∈ Set.Icc (η / 2) (1 - η / 2))
    {c₀' Cb : ℝ} (hD1 : BlockD4First κ K Cb) (hD2 : BlockD4Second κ K c₀' Cb)
    (hCb : 0 ≤ Cb)
    (hblock : ((k + 1 : ℕ) : ℝ) ^ 2 *
      epsW ν (R.corrTol n (m + 1) M₆) (t + Rs) (R.stripCap n (m + 1)) *
      (omegaW κ K (t + Rs) * (1 + ((k + 1 : ℕ) : ℝ))) ≤ c₀')
    {z η' : ℝ} (zp : 0 < z) (hz : 8 * Cb ≤ z) (ep : 0 < η')
    (central : η' ≤ (standardArray (m + 1)).real
      {g | ∀ j, correlatedObservation A g j ≤ t - Rs})
    {bad : Set (Vec n)} (hb : ∀ w ∉ bad, w ∈ R.good x)
    {Xs Prest L₀ ic₀ Λ : ℝ} (hi : 0 ≤ ic₀)
    (hXs : ∀ s, |s - t| ≤ Rs → R.stripCost x s ≤ Xs)
    (hrest : ∀ w ∉ bad, ∀ s, |s - t| ≤ Rs → ∀ A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      (∀ j l, ∑ a, A' j a * A' l a = liftCovG ν (R.boot x w) s j l) →
      exactRest ν d (R.boot x w) s (R.sieve c₀ x (R.boot x w)) k A'
        (liftErrC ν d (R.boot x w) s) ≤ Prest)
    (hLip : ∀ w ∉ bad, ∀ s, |s - t| ≤ Rs →
      |R.correction d k A B₀ lam c₀ x w s - R.correction d k A B₀ lam c₀ x w t| ≤ L₀ * |s - t|)
    (hic : ∀ w ∉ bad, |R.correction d k A B₀ lam c₀ x w t| / gt lam B₀ t ≤ ic₀)
    (hΛ : ∀ w ∉ bad, |RetainedFactoryG.originShift ν (R.parent x) A B₀ κX κY lam t κE κH w| ≤ Λ) :
    RetainedFactoryG ν d (R.parent x) t k A B₀ κX κY lam (kfSel c₀ R.cutoff x)
      κE κH bad Rs c₀ := by
  have hunit : ∀ j, ∑ l, A j l ^ 2 = 1 := by
    intro j
    simp only [sq, fac]
    simpa only [WildCountSupport.Specification.correl, sq] using (data.1.1 j).2.1
  have hK : 0 ≤ C₂ * (1 + Real.log (m + 1 : ℕ)) := by
    have hm : 0 ≤ Real.log (m + 1 : ℕ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
    positivity
  have hf := hc.trans_le (gt_ge_of_reg reg hr₀ pop hunit hcentral.1 hcentral.2)
  have hD := densityLip_of_reg reg pop hunit hcentral.1 hcentral.2
  have hτ : 0 ≤ R.corrTol n (m + 1) M₆ := by
    have h₆ : 0 ≤ M₆ := (integral_nonneg (f := fun y => y (0 : Fin (m + 1)) ^ 6)
      (μ := (P : Measure (Vec (m + 1)))) (fun y => by dsimp; positivity)).trans (data.2 0).2
    have := R.hh
    unfold corrTol
    exact le_min (by norm_num) (by positivity)
  have hcap : 0 ≤ R.stripCap n (m + 1) :=
    mul_nonneg (by positivity) (R.leverage_pos n (m + 1)).le
  have hfields := fun w hw => R.fields data hs hx (hb w hw)
  have hεE : epsW ν (R.corrTol n (m + 1) M₆) (t + Rs) (R.stripCap n (m + 1)) ≤ EW ν (t + Rs) := by
    have hcap₄ := (innerCap_levels R.hB R.hC R.hT (logSize_ge_one n (m + 1))
      (R.leverage_eq n (m + 1)).le hcap le_rfl (by linarith) hu).1
    exact epsW_control ν (by linarith) (min_le_left _ _) (hcap₄.trans (by norm_num))
  have hcorr : ∀ w ∉ bad, ∀ j l, |corrS (R.boot x w) j l - ∑ a, A j a * A l a| ≤
      R.corrTol n (m + 1) M₆ := by
    intro w hw j l
    have hpos : ∀ a, 0 < ∑ i, dev (R.boot x w) i a ^ 2 := by
      intro a
      have hd := (R.column data hs hx a).2.1
      exact lt_of_lt_of_le (by positivity)
        (resample_norm_good (R.parent x) a (NeZero.pos n) hd w
          ((hfields w hw).2.1 a) ((hfields w hw).2.2.1 a))
    refine le_min ?_ (R.corr data hs hx (hb w hw) A fac j l)
    exact (abs_sub _ _).trans ((add_le_add
      (corrS_abs_le_one _ j l (hpos j) (hpos l)) (pop_abs_le_one A hunit j l)).trans (by norm_num))
  have hlev : ∀ s, |s - t| ≤ Rs → 0 < s ∧ s ≤ C * Real.sqrt (logSize n (m + 1)) := by
    intro s hst
    obtain ⟨a, b⟩ := abs_le.mp hst
    constructor <;> linarith
  let lin := fun w hw s hst =>
    LinConsts.build ν d (R.parent x) w s t k A B₀ κX κY lam (R.sieve c₀ x) κE κH
      L₀ _ hK hD hf (hLip w hw s hst) (hfields w hw).2.2.2
  exact RetainedFactoryG.ofBlock B R.weights.1 (zero_le_one.trans R.hB) (NeZero.pos n)
    R.c R.u R.T₀ R.hc R.hu R.damp (fun _ => R.dmax n (m + 1)) (R.dmax_le x)
    (fun j => (R.column data hs hx j).2.1) (unmarkedSel R.cutoff x)
    (fun _ _ => inter_subset_right)
    (fun w hw => (hfields w hw).1) (fun w hw => (hfields w hw).2.1)
    (fun w hw => (hfields w hw).2.2.1)
    (fun j _ => (R.stripM_bounds data hs hx j).1)
    (fun j _ => (R.strip_levels data hs hx (s := t) (by linarith) (by linarith) j).1)
    (fun s hst => ⟨(hlev s hst).1, fun j _ =>
      (R.strip_levels data hs hx (hlev s hst).1 (hlev s hst).2 j).2⟩)
    Xs hXs L₀ _ (Rs + ic₀ + Λ) ic₀ (R.linError d k B₀ κX κY lam t c₀ κE κH x)
    (fun _ => le_max_left _ _) hK hi (fun _ => kfSel_sub _ _ _ _)
    data.1 kp Kp fac hunit hD1 hD2 hCb pop hcap (fun j _ => (R.stripM_bounds data hs hx j).2)
    hτ hεE hblock (by linarith) R.det_pos (fun a => (pop.2.2 a).2) Kp zp hz ep central
    (fun w hw j _ l _ => hcorr w hw j l) Prest hrest
    (fun w => extraDel ν c₀ (R.sieve c₀ x) (R.boot x w) (t - Rs))
    (fun _ => extraDel_nonneg _ _ _ _ _) (fun _ => le_rfl) lin
    (fun w hw s hst => ⟨le_rfl, le_rfl, add_le_add (add_le_add hst (hic w hw)) (hΛ w hw)⟩)
    hic (fun _ _ => le_max_right _ _)

end InnerCuts
end Section811
end OrdinaryWildThreeHalves
