import FixedPopulationCube
import GaussianCubeLevel
import EmpiricalAtomRate

/-!
# Theorem 4.3. Single wild bootstrap for the two-sided maximum

This file uses the Section 3 module search path of the companion project
with Lean 4.19.0. Theorem43Single is the target proposition. The subsequent
theorems specify exactly which parts are proved. See upper_of_fixed_radii
for the conditional rate and Gaussian.exact_grid_criterion for the
independent Gaussian reduction. Both have explicit unproved inputs.

The sampling law is the original product law. A common multiplier acts on
each centered row and the denominator is recomputed. The same observations
determine the statistic and its exact conditional left quantile.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Matrix Topology ENNReal
noncomputable section
namespace SelfNormalized.WildCube
open Experiments Specification EmpiricalCube

/-- The conditional critical value in Algorithm 4, with absolute maximum. -/
def fitted {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (a : ℝ) (x : Rows n p) : ℝ :=
  cutoff (wild ν) .absolute x a

theorem accept_iff {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ)
    (a : ℝ) (x : Rows n p) :
    wildSingle ν .absolute x a ↔ maximum .absolute x ≤ fitted ν a x := Iff.rfl

def signedError (ν : ProbabilityMeasure ℝ) (n : ℕ)
    {p : ℕ} [NeZero p] (P : RowLaw p) (a : ℝ) : ℝ :=
  coverage P (wildSingle (n:=n) ν .absolute) a - a

/-- The multiplier law is fixed before the dimension and the row law.
Matching includes absolute continuity, bounded support and moments 0, 1, 1. -/
structure Parameters (ν : ProbabilityMeasure ℝ) (B η β M κ K b ρ : ℝ) : Prop where
  weights : matching ν B
  eta_pos : 0 < η
  eta_lt : η < 1/2
  beta_pos : 0 < β
  beta_lt : β < 1/3
  moment : 0 ≤ M
  lower : 0 < κ
  ordered : κ ≤ K
  freq_pos : 0 < b
  gap_lo : 0 ≤ ρ
  gap_hi : ρ < 1

/-- Standardized coordinates, the fourth moment, the two spectral bounds and
the projected Cramér gap for coordinates and their centered squares. -/
structure Data (S M κ K b ρ : ℝ) (n : ℕ) {p : ℕ} (P : RowLaw p) : Prop where
  std : standardRows P
  fourth : momentBound P 4 M
  spectrum : spectralBounds P κ K
  gap : projectedGap P ⌈S * (1 + log n)⌉₊ b ρ

/-- The constants are uniform over sample sizes, dimensions, row laws and levels. -/
def Upper (rate : ℕ → ℕ → ℝ) (ν : ProbabilityMeasure ℝ)
    (η β M κ K b ρ : ℝ) : Prop :=
  ∃ C S : ℝ, 0 < C ∧ 0 < S ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], (p : ℝ) ≤ exp ((n : ℝ)^β) →
    ∀ P : RowLaw p, Data S M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C * rate n p

/-- The exponent is evaluated on real n before rounding the dimension up. -/
def gaussianDimension (γ : ℝ) (n : ℕ) : ℕ := ⌈exp ((n : ℝ)^γ)⌉₊

theorem gaussianDimension_pos (γ : ℝ) (n : ℕ) : 0 < gaussianDimension γ n :=
  Nat.ceil_pos.mpr (exp_pos _)

def fourthWeight (ν : ProbabilityMeasure ℝ) : ℝ :=
  ∫ w : ℝ, w^4 ∂(ν : Measure ℝ)

def scaledGaussianError (ν : ProbabilityMeasure ℝ) (γ a : ℝ) (n : ℕ) : ℝ :=
  let p := gaussianDimension γ n
  letI : NeZero p := ⟨(gaussianDimension_pos γ n).ne'⟩
  signedError ν n (PositiveScalar.gaussianRows p) a / ((log (p : ℝ))^2 / n)

/-- The single wild bootstrap limit for independent Gaussian entries.
The value at n = 0 does not affect convergence at infinity. -/
def GaussianLimit (ν : ProbabilityMeasure ℝ) (η β : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < β → ∀ a ∈ Ioo η (1-η),
    Tendsto (scaledGaussianError ν γ a) atTop
      (𝓝 ((1 - fourthWeight ν) * (a * log (1/a))))

/-- Single-bootstrap assertion of Theorem 4.3, including its sharpness limit.
Here bandRemainder n p = log(enp)^2 / n. The third tensor is unrestricted. -/
def Theorem43Single : Prop :=
  ∀ (ν : ProbabilityMeasure ℝ) (B η β M κ K b ρ : ℝ),
    Parameters ν B η β M κ K b ρ →
      Upper bandRemainder ν η β M κ K b ρ ∧ GaussianLimit ν η β

theorem Data.restrict {S T M κ K b ρ : ℝ} {n p : ℕ} [NeZero n] {P : RowLaw p}
    (h : Data T M κ K b ρ n P) (st : S ≤ T) : Data S M κ K b ρ n P := by
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have nl : 0 ≤ 1 + log n := by linarith [log_nonneg n1]
  exact ⟨h.std, h.fourth, h.spectrum, fun J ne hj =>
    h.gap J ne (hj.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right st nl)))⟩

/-- Agreement with the archive's exact rate convention for the single rule. -/
theorem upper_iff_band (rate : ℕ → ℕ → ℝ) (ν : ProbabilityMeasure ℝ) (η β M κ K b ρ : ℝ) :
    Upper rate ν η β M κ K b ρ ↔
    BandRate (fun _ _ _ => wildSingle ν .absolute) rate η β M κ K b ρ := by
  constructor
  · rintro ⟨C,S,cp,sp,H⟩
    refine ⟨C,S,cp,sp,?_⟩
    intro n p _ _ dim P std mom spec gap
    exact H n p dim P ⟨std,mom,spec,gap⟩
  · rintro ⟨C,S,cp,sp,H⟩
    refine ⟨C,S,cp,sp,?_⟩
    intro n p _ _ dim P h
    exact H n p dim P h.std h.fourth h.spectrum h.gap

/-! ## Deterministic Gaussian cube probabilities -/

/-- The fourth-moment remainder inherited from Section 2. This keeps the
logarithm of n attached only to the quadratic dimension term. -/
def relaxed (n p : ℕ) : ℝ :=
  ((ell p)^3 + (ell p)^2 * (1 + log n)^5) / n

theorem relaxed_le {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    relaxed n p ≤ ((bandLog n p)^3 + (bandLog n p)^2 * (1 + log n)^5) / n := by
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have p1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have el : 0 ≤ ell p := by unfold ell; linarith [log_nonneg p1]
  have dl : ell p ≤ bandLog n p := by
    unfold ell bandLog
    have pn : 0 < (p : ℝ) := by linarith
    exact add_le_add le_rfl (Real.log_le_log pn (le_mul_of_one_le_left pn.le n1))
  have nl : 0 ≤ 1 + log n := by linarith [log_nonneg n1]
  unfold relaxed
  gcongr

theorem relaxed_nonneg {n p : ℕ} (hn : 0 < n) (hp : 0 < p) : 0 ≤ relaxed n p := by
  have el : 0 ≤ ell p := by
    unfold ell
    linarith [log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)]
  have nl : 0 ≤ 1 + log n := by
    linarith [log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)]
  unfold relaxed
  positivity

/-- Reflection of the cube kills the odd correction for every row law. -/
theorem cube_expansion {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) (t : ℝ) :
    expansion P A (cube t) 2 n = gaussianBoundary A (cube t) 0 := by
  have symm (x : Vec p) : -x ∈ cube t ↔ x ∈ cube t := by simp [cube]
  have odd := CoefficientParity.oddCoefficient_zero P A symm 2 0
  simp only [Nat.mul_zero, zero_add] at odd
  rw [expansion_two_terms, odd, mul_zero, add_zero]

/-- Actual, unconditional population result for every n and p. It uses the
proved Theorem 2.5 with s = 2 and δ = 1, with arbitrary joint skewness. -/
theorem deterministic_cube {M κ K b ρ : ℝ}
    (m0 : 0 ≤ M) (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ t : ℝ, |rectangleMass P n (cube t) - gaussianBoundary A (cube t) 0| ≤
        C * relaxed n p := by
  have high := (Manuscript.theorem_2_5 2 (by decide) (δ:=1) (by norm_num)
    (by norm_num) m0 kp Kp bp r0 r1).1
  obtain ⟨C,S,cp,sp,H⟩ := AuditRevision.two_term_of_high_order high
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A h fac t
  have hn := NeZero.pos n
  have hp := NeZero.pos p
  have mom : momentBound P (3+1) M := by norm_num; exact h.fourth
  have bound := H n p hn hp P A h.std mom h.spectrum fac h.gap (cube t) (cube_rectangle t)
  rw [cube_expansion, show (3+1:ℝ)=4 by norm_num,
      show (4+1:ℝ)=(5:ℕ) by norm_num, Real.rpow_natCast] at bound
  have logbound := RowCoefficient.fourthLogCut hn hp
  have pos : 0 ≤ PopulationAssembly.logCut (tailScale n p 4 + (ell p)^3 / n) := by
    unfold PopulationAssembly.logCut
    exact add_nonneg zero_le_one (le_max_left ..)
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ cp.le
  calc
    _ ≤ (ell p)^3 / (n:ℝ) + tailScale n p 4 * (1 + log n)^5 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos logbound 5)
        (show 0 ≤ tailScale n p 4 by rw [RowCoefficient.fourthTail hp]; positivity))
    _ = relaxed n p := by rw [RowCoefficient.fourthTail hp]; unfold relaxed; ring

/-- A Gaussian cube whose mass equals the requested level. -/
theorem reference_level {p : ℕ} [NeZero p] (P : RowLaw p)
    (A : Matrix (Fin p) (Fin p) ℝ) (std : standardRows P)
    (fac : ∀ i j, (∑ l, A i l * A j l) = correl P i j)
    {η a : ℝ} (ep : 0 < η) (ha : a ∈ Icc η (1-η)) :
    gaussianBoundary A (cube (factorRadius A a)) 0 = a := by
  have diag (j : Fin p) : (A*A.transpose) j j = 1 := (fac j j).trans (std j).2
  have rank := (gaussian_cube_level A diag ep (ep.trans_le ha.1) ha.2).2.2.2
  let t := factorRadius A a
  have mb : MeasurableSet (cube (p:=p) t) := RowCoefficient.rectangleMeas (cube_rectangle t)
  rw [← ProjectedSandwich.factorLaw_boundary A _ mb, ProjectedSandwich.factorLaw,
      map_measureReal_apply (by unfold Matrix.mulVec dotProduct; fun_prop) mb]
  have same : A.mulVec ⁻¹' cube t = {z | ‖A *ᵥ z‖ ≤ t} := by
    ext z
    exact (pi_norm_le_iff_of_nonempty (A *ᵥ z)).symm
  rw [same]
  exact rank


/-! ## Exact fitted cutoffs and measurable coverage events -/

section Events
variable {n p : ℕ} [NeZero p]

omit [NeZero p] in
private theorem resample_measurable :
    Measurable (fun z : Rows n p × (Fin n → ℝ) => weighted (centered z.1) z.2) := by
  unfold weighted centered
  fun_prop

/-- Exact quantile at a rank fitted on the same array. No conditional density
is needed, even if a centered column vanishes identically. -/
theorem cutoff_measurable (ν : ProbabilityMeasure ℝ) (a : Rows n p → ℝ)
    (hm : Measurable a) (ha : ∀ x, 0 < a x ∧ a x < 1) :
    Measurable (fun x => cutoff (wild ν) .absolute x (a x)) := by
  let N := Measure.pi (fun _ : Fin n => (ν : Measure ℝ))
  let f := fun z : Rows n p × (Fin n → ℝ) =>
    maximum .absolute (weighted (centered z.1) z.2)
  have hf : Measurable f := TwoRunLaws.absolute_max_measurable.comp resample_measurable
  let Q := EmpiricalJoint.scoreKernel N f hf
  have h := EmpiricalJoint.measurable_random_leftQuantile Q
    (fun x => ENNReal.ofReal (a x)) hm.ennreal_ofReal (fun x => by
      exact ⟨ENNReal.ofReal_pos.mpr (ha x).1,
        by simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1) |>.mpr (ha x).2⟩)
  convert h using 1
  funext x
  unfold cutoff EmpiricalProbability.leftQuantile
  congr 1
  ext t
  have law : Q x (Iic t) = N {w | f (x,w) ≤ t} :=
    Measure.map_apply (hf.comp measurable_prodMk_left) measurableSet_Iic
  change a x ≤ (N {w | f (x,w) ≤ t}).toReal ↔ _
  rw [Set.mem_setOf_eq, law, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]

theorem fitted_measurable (ν : ProbabilityMeasure ℝ) {a : ℝ} (ap : 0 < a) (au : a < 1) :
    Measurable (fitted (n:=n) (p:=p) ν a) :=
  cutoff_measurable ν (fun _ => a) measurable_const (fun _ => ⟨ap,au⟩)

theorem accept_measurable (ν : ProbabilityMeasure ℝ) {a : ℝ} (ap : 0 < a) (au : a < 1) :
    MeasurableSet {x : Rows n p | wildSingle ν .absolute x a} :=
  measurableSet_le TwoRunLaws.absolute_max_measurable (fitted_measurable ν ap au)
end Events

/-! ## Evaluation at the fitted radius -/

abbrev sample {p : ℕ} (P : RowLaw p) (n : ℕ) : Measure (Rows n p) :=
  Measure.pi (fun _ : Fin n => (P : Measure (Vec p)))

/-- The two half-open strips count decisions gained and lost when replacing
a deterministic radius t by the wild radius. Strictness at the lower
endpoint follows from the acceptance convention, including in the presence of ties. -/
def crossing (ν : ProbabilityMeasure ℝ) (n : ℕ) {p : ℕ} [NeZero p]
    (P : RowLaw p) (a t : ℝ) : ℝ :=
  (sample P n).real {x | t < maximum .absolute x ∧ maximum .absolute x ≤ fitted ν a x} -
  (sample P n).real {x | fitted ν a x < maximum .absolute x ∧ maximum .absolute x ≤ t}

private theorem gained_minus_lost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    μ.real A - μ.real B = μ.real (A \ B) - μ.real (B \ A) := by
  have h1 : A = (A \ B) ∪ (A ∩ B) := by ext; simp
  have h2 : B = (B \ A) ∪ (A ∩ B) := by ext; simp; tauto
  have d1 : Disjoint (A \ B) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  have d2 : Disjoint (B \ A) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  have e1 := (congrArg μ.real h1).trans (measureReal_union d1 (ha.inter hb))
  have e2 := (congrArg μ.real h2).trans (measureReal_union d2 (ha.inter hb))
  linarith

/-- Exact signed decomposition under the joint sampling law. This is not
an evaluation of the unconditional CDF at a random argument. -/
theorem error_identity (ν : ProbabilityMeasure ℝ) (n : ℕ) {p : ℕ} [NeZero p]
    (P : RowLaw p) {a : ℝ} (ap : 0 < a) (au : a < 1) (t : ℝ) :
    signedError ν n P a = (rectangleMass P n (cube t) - a) + crossing ν n P a t := by
  let A := {x : Rows n p | wildSingle ν .absolute x a}
  let B := {x : Rows n p | maximum .absolute x ≤ t}
  have ma : MeasurableSet A := accept_measurable ν ap au
  have mb : MeasurableSet B := measurableSet_le TwoRunLaws.absolute_max_measurable measurable_const
  have ab : A \ B = {x | t < maximum .absolute x ∧ maximum .absolute x ≤ fitted ν a x} := by
    ext x
    simp only [A,B,mem_diff,mem_setOf_eq,accept_iff,not_le,and_comm]
  have ba : B \ A = {x | fitted ν a x < maximum .absolute x ∧ maximum .absolute x ≤ t} := by
    ext x
    simp only [A,B,mem_diff,mem_setOf_eq,accept_iff,not_le,and_comm]
  have box : B = {x : Rows n p | (fun j => component x j) ∈ cube t} := by
    ext x
    simp only [B,mem_setOf_eq,maximum_le_iff,coordScore,cube]
  have e := gained_minus_lost (sample P n) ma mb
  rw [ab,ba] at e
  change (sample P n).real A - (sample P n).real B = crossing ν n P a t at e
  have rb : (sample P n).real B = rectangleMass P n (cube t) := congrArg (sample P n).real box
  change (sample P n).real A - a = _
  linarith

theorem uniform_iff {ν : ProbabilityMeasure ℝ} {n p : ℕ} [NeZero p]
    {η z : ℝ} (ep : 0 < η) (eu : η < 1/2) (P : RowLaw p) :
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤ z ↔
    ∀ a ∈ Icc η (1-η), |signedError ν n P a| ≤ z := by
  let f := fun a => |signedError ν n P a|
  have bd : BddAbove (f '' Icc η (1-η)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    let A := {x : Rows n p | wildSingle ν .absolute x a}
    change |(sample P n).real A - a| ≤ 1
    have lo : 0 ≤ (sample P n).real A := measureReal_nonneg
    letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
    have hi : (sample P n).real A ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have ne : (f '' Icc η (1-η)).Nonempty :=
    ⟨f η,η,⟨le_rfl,by linarith⟩,rfl⟩
  change sSup (f '' Icc η (1-η)) ≤ z ↔ _
  constructor
  · exact fun h a ha => (le_csSup bd (show f a ∈ f '' Icc η (1-η) from ⟨a,ha,rfl⟩)).trans h
  · intro h
    apply csSup_le ne
    rintro _ ⟨a,ha,rfl⟩
    exact h a ha

/-- No condition on the fitted quantile is needed for this estimate. What
remains after subtracting the signed crossing is a deterministic cube error. -/
theorem error_minus_crossing {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
    (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ a ∈ Icc η (1-η), |signedError ν n P a -
        crossing ν n P a (factorRadius A a)| ≤ C * relaxed n p := by
  obtain ⟨C,S,cp,sp,H⟩ := deterministic_cube h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_lo h.gap_hi
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data fac a ha
  have eq := reference_level P A data.std fac h.eta_pos ha
  have r := H n p P A data fac (factorRadius A a)
  rw [eq] at r
  rw [error_identity ν n P (h.eta_pos.trans_le ha.1)
    (show a < 1 by linarith [ha.2,h.eta_pos]) (factorRadius A a), add_sub_cancel_right]
  exact r

/-- A signed estimate, not a sum of the two nonnegative strip probabilities.
It is required only at the exact deterministic Gaussian radius. -/
def CrossingBound (rate : ℕ → ℕ → ℝ) (ν : ProbabilityMeasure ℝ)
    (η β M κ K b ρ : ℝ) : Prop :=
  ∃ C S : ℝ, 0 < C ∧ 0 < S ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], (p : ℝ) ≤ exp ((n : ℝ)^β) →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ a ∈ Icc η (1-η), |crossing ν n P a (factorRadius A a)| ≤ C * rate n p

/-- Necessary and sufficient remaining estimate at the relaxed rate.
The two directions preserve the same projected gap and dimension range. -/
theorem relaxed_iff_crossing {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
    (h : Parameters ν B η β M κ K b ρ) :
    Upper relaxed ν η β M κ K b ρ ↔ CrossingBound relaxed ν η β M κ K b ρ := by
  obtain ⟨C,S,cp,sp,H⟩ := error_minus_crossing h
  constructor
  · rintro ⟨E,T,ep,_,G⟩
    refine ⟨C+E,max S T,add_pos cp ep,sp.trans_le (le_max_left ..),?_⟩
    intro n p _ _ dim P A data fac a ha
    have e := (uniform_iff h.eta_pos h.eta_lt P).mp
      (G n p dim P (data.restrict (le_max_right ..))) a ha
    have u := H n p P A (data.restrict (le_max_left ..)) fac a ha
    rw [add_mul]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1,(abs_le.mp u).2],
      by linarith [(abs_le.mp e).2,(abs_le.mp u).1]⟩
  · rintro ⟨E,T,ep,_,G⟩
    refine ⟨C+E,max S T,add_pos cp ep,sp.trans_le (le_max_left ..),?_⟩
    intro n p _ _ dim P data
    obtain ⟨A,fac⟩ := Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
    apply (uniform_iff h.eta_pos h.eta_lt P).mpr
    intro a ha
    have e := G n p dim P A (data.restrict (le_max_right ..)) fac a ha
    have u := H n p P A (data.restrict (le_max_left ..)) fac a ha
    rw [add_mul]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1,(abs_le.mp u).1],
      by linarith [(abs_le.mp e).2,(abs_le.mp u).2]⟩


/-! ## Invariance and the sign of the sharpness coefficient -/

/-- Reflection preserves the decision path by path. This uses the fitted
cutoff of the original data, without assuming symmetry of either law. -/
theorem reflection {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ)
    (a : ℝ) (x : Rows n p) :
    fitted ν a (-x) = fitted ν a x ∧
    (wildSingle ν .absolute (-x) a ↔ wildSingle ν .absolute x a) := by
  have comp (z : Rows n p) (j : Fin p) : component (-z) j = -component z j := by
    simp [component,columnNorm,Finset.sum_neg_distrib,neg_div]
  have score (z : Rows n p) : maximum .absolute (-z) = maximum .absolute z := by
    simp [maximum,coordScore,comp]
  have draw (w : Fin n → ℝ) : weighted (centered (-x)) w = -weighted (centered x) w := by
    ext i j
    simp [weighted,centered,Finset.sum_neg_distrib]
    ring
  have q : fitted ν a (-x) = fitted ν a x := by
    simp only [fitted,cutoff,wild,mem_setOf_eq,draw,score]
  exact ⟨q, by rw [accept_iff,accept_iff,q,score]⟩

/-- Positive changes of coordinate units commute with both centering and
resampling. This justifies using standardized rows in the rate statement. -/
theorem scale_invariance {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ)
    (a : ℝ) (x : Rows n p) (d : Vec p) (hd : ∀ j, 0 < d j) :
    let y : Rows n p := fun i => Manuscript.coordinateScale d (x i)
    fitted ν a y = fitted ν a x ∧
    (wildSingle ν .absolute y a ↔ wildSingle ν .absolute x a) := by
  let f : Rows n p → Rows n p := fun z i => Manuscript.coordinateScale d (z i)
  change fitted ν a (f x) = fitted ν a x ∧
    (wildSingle ν .absolute (f x) a ↔ wildSingle ν .absolute x a)
  have score (z : Rows n p) : maximum .absolute (f z) = maximum .absolute z := by
    simp only [maximum,f,Manuscript.component_scale z d hd]
  have draw (w : Fin n → ℝ) :
      weighted (centered (f x)) w = f (weighted (centered x) w) := by
    ext i j
    simp only [f,weighted,centered,Manuscript.coordinateScale,← Finset.mul_sum]
    ring
  have q : fitted ν a (f x) = fitted ν a x := by
    simp only [fitted,cutoff,wild,mem_setOf_eq,draw,score]
  exact ⟨q, by rw [accept_iff,accept_iff,q,score]⟩

theorem signedError_scale {p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (n : ℕ)
    (P : RowLaw p) (d : Vec p) (hd : ∀ j, 0 < d j) {a : ℝ} (ap : 0 < a) (au : a < 1) :
    signedError ν n (Manuscript.scaledRows P d) a = signedError ν n P a := by
  let f : Rows n p → Rows n p := fun x i => Manuscript.coordinateScale d (x i)
  have law : MeasurePreserving f (sample P n) (sample (Manuscript.scaledRows P d) n) := by
    apply measurePreserving_pi
    intro i
    exact ⟨measurable_pi_lambda _ (fun j => measurable_const.mul (measurable_pi_apply j)),rfl⟩
  let A := {x : Rows n p | wildSingle ν .absolute x a}
  have ha : MeasurableSet A := accept_measurable ν ap au
  have same : f ⁻¹' A = A := Set.ext fun x => (scale_invariance ν a x d hd).2
  change (sample (Manuscript.scaledRows P d) n).real A - a = (sample P n).real A - a
  rw [← law.map_eq,map_measureReal_apply law.measurable ha,same]

/-- Pearson's moment inequality for the matching weights follows by
integrating the square of w^2 - w - 1. -/
theorem fourthWeight_ge_two {ν : ProbabilityMeasure ℝ} {B : ℝ}
    (hm : matching ν B) : 2 ≤ fourthWeight ν := by
  obtain ⟨_,bd,mean,var,third⟩ := hm
  let μ := (ν : Measure ℝ)
  have moments (j : ℕ) : Integrable (fun w : ℝ => w^j) μ := by
    apply (integrable_const (μ:=μ) (B^j)).mono' (by fun_prop)
    filter_upwards [bd] with w hw
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg w) hw _
  have first : Integrable (fun w : ℝ => w) μ := by simpa using moments 1
  have pos : 0 ≤ ∫ w : ℝ, (w^4 - 2*w^3 - w^2 + 2*w + 1) ∂μ := by
    apply integral_nonneg
    intro w
    exact (sq_nonneg (w^2-w-1)).trans_eq (by ring)
  have i : Integrable (fun w : ℝ => w^4 - 2*w^3) μ := (moments 4).sub ((moments 3).const_mul 2)
  have j : Integrable (fun w : ℝ => w^4 - 2*w^3 - w^2) μ := i.sub (moments 2)
  have k : Integrable (fun w : ℝ => w^4 - 2*w^3 - w^2 + 2*w) μ := j.add (first.const_mul 2)
  rw [integral_add k (integrable_const _), integral_add j (first.const_mul 2),
      integral_sub i (moments 2), integral_sub (moments 4) ((moments 3).const_mul 2),
      integral_const_mul,integral_const_mul,integral_const] at pos
  dsimp [μ] at pos
  simp only [mean,var,third,measureReal_univ_eq_one,one_smul] at pos
  unfold fourthWeight
  linarith

/-- The proposed Gaussian coefficient is strictly negative for every
admissible weight law and interior level. This sign calculation alone does
not establish convergence of the normalized errors. -/
theorem coefficient_neg {ν : ProbabilityMeasure ℝ} {B a : ℝ} (hm : matching ν B)
    (ap : 0 < a) (au : a < 1) :
    (1 - fourthWeight ν) * (a * log (1/a)) < 0 := by
  have l : 0 < log (1/a) := log_pos ((lt_div_iff₀ ap).mpr (by linarith))
  exact mul_neg_of_neg_of_pos (by linarith [fourthWeight_ge_two hm]) (mul_pos ap l)


/-! ## A formulation using only deterministic threshold evaluations -/

/-- The event can be tested at a countable family of deterministic thresholds.
The CDF at q still uses the same parent x as the observed maximum. -/
def rankRejection (ν : ProbabilityMeasure ℝ) (a : ℝ) (n p : ℕ) [NeZero p] :
    Set (Rows n p) :=
  ⋃ q : ℚ, {x | (q:ℝ) < maximum .absolute x ∧
    a ≤ wild ν x {y | maximum .absolute y ≤ (q:ℝ)}}

/-- Exact complement of the left-quantile test, even at a jump or a flat
interval of the conditional distribution. -/
theorem reject_iff {n p : ℕ} [NeZero n] [NeZero p] (ν : ProbabilityMeasure ℝ)
    (x : Rows n p) {a : ℝ} (ap : 0 < a) (au : a ≤ 1) :
    ¬ wildSingle ν .absolute x a ↔ x ∈ rankRejection ν a n p := by
  let F : ℝ → ℝ := fun t => wild ν x {y | maximum .absolute y ≤ t}
  let H := {t | a ≤ F t}
  have mono : Monotone F := by
    intro s t h
    let N := Measure.pi (fun _ : Fin n => (ν : Measure ℝ))
    let E := fun v : ℝ => {w : Fin n → ℝ | maximum .absolute (weighted (centered x) w) ≤ v}
    change N.real (E s) ≤ N.real (E t)
    exact measureReal_mono (fun _ hw => le_trans hw h)
  have ne : H.Nonempty := by
    refine ⟨sqrt n,?_⟩
    have full : {y : Rows n p | maximum .absolute y ≤ sqrt n} = univ :=
      Set.eq_univ_of_forall fun y => (abs_le.mp (EmpiricalTube.root_support .absolute y)).2
    change a ≤ wild ν x {y | maximum .absolute y ≤ sqrt n}
    simpa [full,wild] using au
  have lb : BddBelow H := by
    refine ⟨-sqrt n,?_⟩
    intro t ht
    by_contra! bad
    have empty : {y : Rows n p | maximum .absolute y ≤ t} = ∅ := by
      ext y
      exact iff_of_false (fun h => (not_le.mpr bad)
        ((abs_le.mp (EmpiricalTube.root_support .absolute y)).1.trans h)) id
    change a ≤ wild ν x {y | maximum .absolute y ≤ t} at ht
    simp [empty,wild] at ht
    exact (not_le.mpr ap) ht
  rw [accept_iff,not_le]
  change sInf H < maximum .absolute x ↔ _
  rw [csInf_lt_iff lb ne,rankRejection,mem_iUnion]
  constructor
  · rintro ⟨t,ht,lt⟩
    obtain ⟨q,hq,qm⟩ := exists_rat_btwn lt
    exact ⟨q,qm,le_trans ht (mono hq.le)⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,hq.2,hq.1⟩

/-- An alternative target for an analytic estimate. The expression on the
right contains neither the random quantile nor a conditional inverse. -/
theorem crossing_as_rejection {n p : ℕ} [NeZero n] [NeZero p]
    (ν : ProbabilityMeasure ℝ) (P : RowLaw p) {a : ℝ}
    (ap : 0 < a) (au : a < 1) (t : ℝ) :
    crossing ν n P a t =
      (sample P n).real {x | t < maximum .absolute x} -
      (sample P n).real (rankRejection ν a n p) := by
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  let A := {x : Rows n p | wildSingle ν .absolute x a}
  let B := {x : Rows n p | maximum .absolute x ≤ t}
  have eqA : rankRejection ν a n p = Aᶜ := Set.ext fun x => (reject_iff ν x ap au.le).symm
  have eqB : {x : Rows n p | t < maximum .absolute x} = Bᶜ := by ext; simp [B]
  have ma : MeasurableSet A := accept_measurable ν ap au
  have mb : MeasurableSet B := measurableSet_le TwoRunLaws.absolute_max_measurable measurable_const
  have box : B = {x : Rows n p | (fun j => component x j) ∈ cube t} := by
    ext x
    simp only [B,mem_setOf_eq,maximum_le_iff,coordScore,cube]
  have e := error_identity ν n P ap au t
  have rb : (sample P n).real B = rectangleMass P n (cube t) := congrArg (sample P n).real box
  change (sample P n).real A - a = _ at e
  rw [eqA,eqB,measureReal_compl ma,measureReal_compl mb]
  linarith

/-- At fixed p the deterministic term is O(1/n) without a logarithm. -/
theorem fixed_dimension_reduction (p : ℕ) [NeZero p] {ν : ProbabilityMeasure ℝ}
    {B η β M κ K b ρ : ℝ} (h : Parameters ν B η β M κ K b ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
      standardRows P → momentBound P 4 M → spectralBounds P κ K →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
      ∀ a ∈ Icc η (1-η), |signedError ν n P a -
        crossing ν n P a (factorRadius A a)| ≤ C / n := by
  obtain ⟨C,cp,H⟩ := raw_cube_gaussian p (NeZero.pos p) h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_lo h.gap_hi
  refine ⟨C,cp,?_⟩
  intro n _ P A std mom spec fac gap a ha
  have r := H n (NeZero.pos n) P A std mom spec fac gap (factorRadius A a)
  rw [reference_level P A std fac h.eta_pos ha] at r
  rw [error_identity ν n P (h.eta_pos.trans_le ha.1)
    (show a < 1 by linarith [ha.2,h.eta_pos]) (factorRadius A a), add_sub_cancel_right]
  exact r

end SelfNormalized.WildCube
end


/-! ## Splice Geometry -/

/-!
# Independent Gaussian columns and the single wild cutoff

Splice the sample mean and residual length of one column with the residual
direction of an independent column. The proof of the Gaussian law of this
splice uses rotations in the subspace orthogonal to the constant vector.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar
variable {n : ℕ}

def axis (n : ℕ) : vectorN n := (coeffs n).symm (fun _ => 1)
def avg (x : vectorN n) : ℝ := ⟪x, axis n⟫ / n
def residual (x : vectorN n) : vectorN n := x - avg x • axis n
def dir (x : vectorN n) : vectorN n := ‖residual x‖⁻¹ • residual x
def splice (x y : vectorN n) : vectorN n := avg x • axis n + ‖residual x‖ • dir y

theorem avg_sum (x : vectorN n) : avg x = (∑ i, x i) / n := by
  rw [avg,PiLp.inner_apply]
  have hx (i : Fin n) : axis n i = 1 := rfl
  simp [hx]

theorem norm_sq (x : vectorN n) : ‖x‖^2 = ∑ i, (x i)^2 := by
  simpa [Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) x

theorem res_axis (x : vectorN n) : ⟪residual x, axis n⟫ = 0 := by
  have e : ⟪axis n,axis n⟫ = (n:ℝ) := by
    rw [real_inner_self_eq_norm_sq,norm_sq]
    have hx (i : Fin n) : axis n i = 1 := rfl
    simp [hx]
  rw [residual,inner_sub_left,real_inner_smul_left,e,avg]
  by_cases h : n = 0
  · subst n
    simp [PiLp.inner_apply]
  · rw [div_mul_cancel₀ _ (by exact_mod_cast h),sub_self]

theorem dir_axis (x : vectorN n) : ⟪dir x,axis n⟫ = 0 := by
  rw [dir,real_inner_smul_left,res_axis,mul_zero]

theorem direction_unit {x : vectorN n} (hx : residual x ≠ 0) : ‖dir x‖ = 1 := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem reconstruct (x : vectorN n) :
    avg x • axis n + ‖residual x‖ • dir x = x := by
  have h : ‖residual x‖ • dir x = residual x := by
    by_cases z : residual x = 0
    · simp [dir,z]
    · rw [dir,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr z),one_smul]
  rw [h,residual,add_sub_cancel]

theorem splice_measurable :
    Measurable (fun w : vectorN n × vectorN n => splice w.1 w.2) := by
  unfold splice dir residual avg
  fun_prop

theorem splice_avg (x y : vectorN n) : avg (splice x y) = avg x := by
  conv_rhs => rw [← reconstruct x]
  simp only [avg,splice,inner_add_left,real_inner_smul_left,dir_axis,mul_zero,add_zero]

theorem splice_res (x y : vectorN n) :
    residual (splice x y) = ‖residual x‖ • dir y := by
  rw [residual,splice_avg,splice,add_sub_cancel_left]

theorem splice_norm (x y : vectorN n) (hy : residual y ≠ 0) :
    ‖splice x y‖ = ‖x‖ := by
  let z := ‖residual x‖ • dir y
  have eqn : ‖residual x‖ = ‖z‖ := by
    rw [show z = _ from rfl,norm_smul,direction_unit hy,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),mul_one]
  let Q := Submodule.reflection (Submodule.span ℝ ({residual x - z} : Set (vectorN n)))ᗮ
  have Qa : Q (axis n) = axis n := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_left,res_axis,show z = ‖residual x‖ • dir y from rfl,
        real_inner_smul_left,dir_axis,mul_zero,sub_zero]
  have Qr : Q (residual x) = z := Submodule.reflection_sub eqn
  have e : Q x = splice x y := by
    calc
      Q x = Q (avg x • axis n + residual x) := by rw [residual,add_sub_cancel]
      _ = _ := by rw [map_add,map_smul,Qa,Qr]; rfl
  rw [← e,Q.norm_map]

theorem scatter_ae {m : ℕ} (hm : 0 < m) :
    ∀ᵐ x ∂iidNormal (m+1), 0 < Student.scatter x := by
  obtain ⟨F,hF,Fid⟩ := gaussian_orthogonal_design m
  have hs : ∀ᵐ z ∂scatterLaw m, ∀ i, 0 < z i := by
    apply ae_all_iff.mpr
    intro i
    exact (eval_preserve squaredNormal i).quasiMeasurePreserving.ae chi_positive
  have hp : ∀ᵐ w ∂(scatterLaw m).prod normalRef, ∀ i, 0 < w.1 i :=
    Measure.quasiMeasurePreserving_fst.ae hs
  filter_upwards [hF.quasiMeasurePreserving.ae hp] with x hx
  rw [← (Fid x).2]
  exact Finset.sum_pos (fun i _ => hx i) ⟨⟨0,hm⟩,Finset.mem_univ _⟩

theorem residual_ae (hn : 2 ≤ n) : ∀ᵐ x ∂iidNormal n, residual ((coeffs n).symm x) ≠ 0 := by
  cases n with
  | zero => omega
  | succ m =>
    filter_upwards [scatter_ae (m:=m) (by omega)] with x hx
    intro z
    have e := norm_sq (residual ((coeffs (m+1)).symm x))
    have eq (i : Fin (m+1)) :
        residual ((coeffs (m+1)).symm x) i = x i - Student.total x / ↑(m+1) := by
      rw [residual,avg_sum]
      change x i - _ * (1:ℝ) = _
      rw [mul_one]
      rfl
    simp_rw [eq] at e
    change ‖residual ((coeffs (m+1)).symm x)‖ ^ 2 = Student.scatter x at e
    rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)] at e
    exact (ne_of_lt hx) e

theorem res_vec_ae (hn : 2 ≤ n) : ∀ᵐ x ∂gaussianVec n, residual x ≠ 0 := by
  have h : MeasurePreserving (coeffs n).symm (iidNormal n) (gaussianVec n) :=
    (coeffs n).symm.measurable.measurePreserving _
  filter_upwards [(h.symm).quasiMeasurePreserving.ae (residual_ae hn)] with x hx
  simpa using hx


theorem rotate_direction (Q : vectorN n ≃ₗᵢ[ℝ] vectorN n)
    (qa : Q (axis n) = axis n) (y : vectorN n) :
    dir (Q y) = Q (dir y) := by
  have a : avg (Q y) = avg y := by
    rw [avg,avg,← qa,Q.inner_map_map]
    rw [qa]
  have b : residual (Q y) = Q (residual y) := by
    rw [residual,residual,map_sub,map_smul,qa,a]
  rw [dir,dir,b,Q.norm_map,map_smul]

/-- A reflection interchanges the two scaled residual vectors and fixes the
constant vector. Working with scaled residuals also covers zero vectors. -/
theorem inner_interchange (x v : vectorN n) :
    ∃ Q : vectorN n ≃ₗᵢ[ℝ] vectorN n,
      ∀ y : vectorN n, ⟪splice x y, v⟫ = ⟪x, splice v (Q y)⟫ := by
  let u := ‖residual x‖ • residual v
  let w := ‖residual v‖ • residual x
  have eqn : ‖u‖ = ‖w‖ := by
    simp only [u,w,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_comm ..
  let Q := Submodule.reflection (Submodule.span ℝ ({u - w} : Set (vectorN n)))ᗮ
  have Qa : Q (axis n) = axis n := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp only [u,w,inner_sub_left,real_inner_smul_left,res_axis,mul_zero,sub_zero]
  have Qu : Q u = w := Submodule.reflection_sub eqn
  refine ⟨Q,?_⟩
  intro y
  have core : ⟪dir y,u⟫ = ⟪dir (Q y),w⟫ := by
    rw [rotate_direction Q Qa,← Qu,Q.inner_map_map]
  have reduce (a z : vectorN n) : ⟪dir a, residual z⟫ = ⟪dir a,z⟫ := by
    rw [residual,inner_sub_right,real_inner_smul_right,dir_axis,mul_zero,sub_zero]
  simp only [u,w,real_inner_smul_right,reduce] at core
  rw [real_inner_comm (splice v (Q y)) x,splice,splice,inner_add_left,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,core]
  rw [avg,avg,real_inner_comm v (axis n),real_inner_comm x (axis n)]
  ring

def wave (x y : vectorN n) : ℂ := Complex.exp (↑⟪x,y⟫ * Complex.I)

theorem wave_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → vectorN n}
    (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun z => wave (f z) (g z)) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by unfold wave; fun_prop))
  exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le

end SelfNormalized.WildCube.Gaussian
end

/-! ## Gaussian Swap -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar
variable {n : ℕ}

theorem wave_switch (x v : vectorN n) :
    (∫ y, wave (splice x y) v ∂gaussianVec n) = ∫ y, wave x (splice v y) ∂gaussianVec n := by
  obtain ⟨Q,q⟩ := inner_interchange x v
  have em : MeasurableEmbedding Q := Q.toHomeomorph.measurableEmbedding
  calc
    _ = ∫ y, wave x (splice v (Q y)) ∂gaussianVec n := by simp only [wave,q]
    _ = _ := (gaussianVec_rotation Q).integral_comp em (fun y => wave x (splice v y))

theorem wave_normal (v y : vectorN n) (hy : residual y ≠ 0) :
    (∫ x, wave x (splice v y) ∂gaussianVec n) = charFun (gaussianVec n) v := by
  unfold wave
  rw [← charFun_apply,gaussianVec_charFun,gaussianVec_charFun,splice_norm v y hy]

private theorem exchange {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F H : Ω × Ω → ℂ) (mf : Measurable F) (mh : Measurable H)
    (nf : ∀ z, ‖F z‖ = 1) (nh : ∀ z, ‖H z‖ = 1)
    (eq : ∀ x, (∫ y, F (x,y) ∂μ) = ∫ y, H (x,y) ∂μ) :
    (∫ z, F z ∂μ.prod μ) = ∫ y, ∫ x, H (x,y) ∂μ ∂μ := by
  have hf : Integrable F (μ.prod μ) :=
    (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ fun z => (nf z).le)
  have hh : Integrable H (μ.prod μ) :=
    (integrable_const (1:ℝ)).mono' mh.aestronglyMeasurable (ae_of_all _ fun z => (nh z).le)
  rw [← integral_prod_symm H hh,integral_prod F hf,integral_prod H hh]
  exact integral_congr_ae (ae_of_all _ eq)

theorem product_wave (v : vectorN n) :
    (∫ z : vectorN n × vectorN n, wave (splice z.1 z.2) v ∂(gaussianVec n).prod (gaussianVec n)) =
    ∫ y, ∫ x, wave x (splice v y) ∂gaussianVec n ∂gaussianVec n := by
  refine exchange (gaussianVec n) (fun z => wave (splice z.1 z.2) v)
    (fun z => wave z.1 (splice v z.2)) ?_ ?_ ?_ ?_ (fun x => wave_switch x v)
  · unfold wave splice dir residual avg
    fun_prop
  · unfold wave splice dir residual avg
    fun_prop
  · intro z
    exact Complex.norm_exp_ofReal_mul_I _
  · intro z
    exact Complex.norm_exp_ofReal_mul_I _

theorem map_wave (v : vectorN n) :
    charFun (((gaussianVec n).prod (gaussianVec n)).map
      (fun z => splice z.1 z.2)) v =
    (∫ z : vectorN n × vectorN n, wave (splice z.1 z.2) v ∂(gaussianVec n).prod (gaussianVec n)) := by
  rw [charFun_apply]
  exact integral_map splice_measurable.aemeasurable
    (show AEStronglyMeasurable (fun w => wave w v) _ from
      Measurable.aestronglyMeasurable (by unfold wave; fun_prop))

/-- A new Gaussian column with its mean and residual length supplied by
the first draw, and its residual direction supplied by the second. -/
theorem gaussian_splice_preserving (hn : 2 ≤ n) :
    MeasurePreserving (fun z : vectorN n × vectorN n => splice z.1 z.2)
      ((gaussianVec n).prod (gaussianVec n)) (gaussianVec n) := by
  refine ⟨splice_measurable, Measure.ext_of_charFun ?_⟩
  funext v
  rw [map_wave,product_wave]
  calc
    _ = ∫ _ : vectorN n, charFun (gaussianVec n) v ∂gaussianVec n := by
      apply integral_congr_ae
      filter_upwards [res_vec_ae hn] with y hy
      exact wave_normal v y hy
    _ = _ := by rw [integral_const,measureReal_univ_eq_one,one_smul]

end SelfNormalized.WildCube.Gaussian
end

/-! ## Gaussian Columns -/

/-! # A product coupling for the observed score and fitted wild cutoff -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar
variable {n p : ℕ}

def oneColumn (z : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  coeffs n (splice ((coeffs n).symm z.1) ((coeffs n).symm z.2))

theorem column_law (hn : 2 ≤ n) :
    MeasurePreserving (oneColumn (n:=n)) ((iidNormal n).prod (iidNormal n)) (iidNormal n) := by
  have h : MeasurePreserving (coeffs n).symm (iidNormal n) (gaussianVec n) :=
    (coeffs n).symm.measurable.measurePreserving _
  exact (MeasurePreserving.symm (coeffs n).symm h).comp
    ((gaussian_splice_preserving hn).comp (h.prod h))

def col (x : Rows n p) (j : Fin p) : vectorN n :=
  (coeffs n).symm fun i => x i j

def combine (x y : Rows n p) : Rows n p :=
  fun i j => splice (col x j) (col y j) i

abbrev arrayLaw (n p : ℕ) : Measure (Rows n p) :=
  Measure.pi (fun _ : Fin n => iidNormal p)

instance arrayProb (n p : ℕ) : IsProbabilityMeasure (arrayLaw n p) :=
  Measure.pi.instIsProbabilityMeasure _

/-- The combined matrix has the original product law in row-first order. -/
theorem combine_law (hn : 2 ≤ n) :
    MeasurePreserving (fun z : Rows n p × Rows n p => combine z.1 z.2)
      ((arrayLaw n p).prod (arrayLaw n p)) (arrayLaw n p) := by
  have first := (sample_transpose n p).prod (sample_transpose n p)
  have pair := measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) (Fin n → ℝ)
    (Fin p) (fun _ => iidNormal n) (fun _ => iidNormal n)
  have columns := measurePreserving_pi
    (fun _ : Fin p => (iidNormal n).prod (iidNormal n)) (fun _ => iidNormal n)
    (f:=fun _ => oneColumn (n:=n)) (fun _ => column_law hn)
  have unpack := MeasurePreserving.symm
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℝ) (Fin n → ℝ) (Fin p)) pair
  have both := unpack.comp first
  have joined := columns.comp both
  have final := (sample_transpose p n).comp joined
  exact final

def regular (x : Rows n p) : Prop := ∀ j, residual (col x j) ≠ 0

theorem regular_ae (hn : 2 ≤ n) (p : ℕ) : ∀ᵐ x ∂arrayLaw n p, regular x := by
  have each : ∀ᵐ z ∂Measure.pi (fun _ : Fin p => iidNormal n),
      ∀ j, residual ((coeffs n).symm (z j)) ≠ 0 := by
    apply ae_all_iff.mpr
    intro j
    exact Measure.pi_eval_preimage_null (fun _ : Fin p => iidNormal n)
      (i:=j) (s:={w | ¬ residual ((coeffs n).symm w) ≠ 0}) (ae_iff.mp (residual_ae hn))
  exact (sample_transpose n p).quasiMeasurePreserving.ae each

theorem col_combine (x y : Rows n p) (j : Fin p) :
    col (combine x y) j = splice (col x j) (col y j) := rfl

theorem mean_col (x : Rows n p) (j : Fin p) :
    avg (col x j) = (∑ i, x i j) / n := avg_sum _

theorem col_residual (x : Rows n p) (j : Fin p) (i : Fin n) :
    residual (col x j) i = centered x i j := by
  rw [residual,mean_col]
  change x i j - ((∑ k, x k j) / n) * (1:ℝ) = _
  rw [mul_one]
  rfl

theorem col_norm (x : Rows n p) (j : Fin p) :
    columnNorm x j = ‖col x j‖ := by
  unfold columnNorm
  change √(∑ i, (col x j i)^2) = _
  rw [← norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem combine_component (hn : 2 ≤ n) (x y : Rows n p) (hy : regular y) (j : Fin p) :
    component (combine x y) j = component x j := by
  have h := splice_avg (col x j) (col y j)
  rw [← col_combine,mean_col,mean_col] at h
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [div_left_inj' nz] at h
  rw [component,component,h,col_norm,col_norm,col_combine,splice_norm _ _ (hy j)]

theorem combine_score [NeZero p] (hn : 2 ≤ n) (x y : Rows n p) (hy : regular y) :
    maximum .absolute (combine x y) = maximum .absolute x := by
  simp only [maximum,combine_component hn x y hy]

/-- The centered columns of the splice differ from those of y by positive
factors. This identity holds for each individual multiplier draw. -/
theorem combine_cutoff [NeZero p] (ν : ProbabilityMeasure ℝ) (x y : Rows n p)
    (hx : regular x) (hy : regular y) (a : ℝ) :
    fitted ν a (combine x y) = fitted ν a y := by
  let d := fun j => ‖residual (col x j)‖ * ‖residual (col y j)‖⁻¹
  have pos (j) : 0 < d j :=
    mul_pos (norm_pos_iff.mpr (hx j)) (inv_pos.mpr (norm_pos_iff.mpr (hy j)))
  have cent (i : Fin n) (j : Fin p) : centered (combine x y) i j = d j * centered y i j := by
    rw [← col_residual, col_combine,splice_res,dir,smul_smul,← col_residual]
    rfl
  have draw (w : Fin n → ℝ) : weighted (centered (combine x y)) w =
      fun i => Manuscript.coordinateScale d (weighted (centered y) w i) := by
    ext i j
    simp only [weighted,cent,Manuscript.coordinateScale]
    ring
  have eq (w : Fin n → ℝ) :
      maximum .absolute (weighted (centered (combine x y)) w) =
      maximum .absolute (weighted (centered y) w) := by
    rw [draw]
    simp only [maximum, Manuscript.component_scale (weighted (centered y) w) d pos]
  simp only [fitted,cutoff,wild,mem_setOf_eq,eq]

/-- Any measurable joint query about the observed maximum and the fitted
cutoff has the same probability when the cutoff uses an independent copy. -/
theorem score_cutoff_joint [NeZero p] (hn : 2 ≤ n) (ν : ProbabilityMeasure ℝ)
    {a : ℝ} (ap : 0 < a) (au : a < 1) (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    (arrayLaw n p) {x | (maximum .absolute x, fitted ν a x) ∈ E} =
      ((arrayLaw n p).prod (arrayLaw n p))
        {z | (maximum .absolute z.1, fitted ν a z.2) ∈ E} := by
  let A := {x : Rows n p | (maximum .absolute x, fitted ν a x) ∈ E}
  have m : MeasurableSet A :=
    (TwoRunLaws.absolute_max_measurable.prodMk (fitted_measurable ν ap au)) hE
  rw [← (combine_law (p:=p) hn).measure_preimage m.nullMeasurableSet]
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (regular_ae hn p),
    Measure.quasiMeasurePreserving_snd.ae (regular_ae hn p)] with z hx hy
  apply propext
  change (maximum .absolute (combine z.1 z.2),fitted ν a (combine z.1 z.2)) ∈ E ↔ _
  rw [combine_score hn z.1 z.2 hy,combine_cutoff ν z.1 z.2 hx hy]
  rfl

end SelfNormalized.WildCube.Gaussian
end

/-! ## Gaussian Coverage -/

/-! # Exact decoupling of single wild coverage for independent Gaussian entries -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar EmpiricalCube
variable {n p : ℕ} [NeZero p]

/-- Independence is a consequence of the joint law. Both random variables
on the left are computed on the same original sample. -/
theorem independent (hn : 2 ≤ n) (ν : ProbabilityMeasure ℝ)
    {a : ℝ} (ap : 0 < a) (au : a < 1) :
    IndepFun (fun x : Rows n p => maximum .absolute x) (fitted ν a) (arrayLaw n p) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t ms mt
  exact (score_cutoff_joint (p:=p) hn ν ap au (s ×ˢ t) (ms.prod mt)).trans
    (Measure.prod_prod ((fun x => maximum .absolute x) ⁻¹' s) (fitted ν a ⁻¹' t))

/-- The distribution to be evaluated at the random cutoff. -/
def observedCDF (n p : ℕ) (t : ℝ) : ℝ := rectangleMass (gaussianRows p) n (cube t)

/-- Reference CDF of a maximum of p absolute independent standard normals. -/
def referenceCDF (p : ℕ) (t : ℝ) : ℝ := (iidNormal p).real (cube t)

theorem observed_as_event (n p : ℕ) [NeZero p] (t : ℝ) :
    observedCDF n p t = (arrayLaw n p).real {x | maximum .absolute x ≤ t} := by
  have e : {x : Rows n p | (fun j => component x j) ∈ cube t} =
      {x | maximum .absolute x ≤ t} := by
    ext x
    simp only [cube,mem_setOf_eq,maximum_le_iff,coordScore]
  exact congrArg (arrayLaw n p).real e

/-- Exact integral formula for the original, unsplit algorithm. The second
array in the proof is a coupling device, not an input to the algorithm. -/
theorem coverage_formula (hn : 2 ≤ n) (ν : ProbabilityMeasure ℝ)
    {a : ℝ} (ap : 0 < a) (au : a < 1) :
    Integrable (fun x => observedCDF n p (fitted ν a x)) (arrayLaw n p) ∧
    coverage (gaussianRows p) (wildSingle (n:=n) ν .absolute) a =
      ∫ x, observedCDF n p (fitted ν a x) ∂arrayLaw n p := by
  let μ := arrayLaw n p
  let S := {z : Rows n p × Rows n p | maximum .absolute z.2 ≤ fitted ν a z.1}
  have m : MeasurableSet S := measurableSet_le
    (TwoRunLaws.absolute_max_measurable.comp measurable_snd)
    ((fitted_measurable ν ap au).comp measurable_fst)
  have law := score_cutoff_joint (p:=p) hn ν ap au
    {w | w.1 ≤ w.2} (measurableSet_le measurable_fst measurable_snd)
  have cov : coverage (gaussianRows p) (wildSingle (n:=n) ν .absolute) a =
      (μ.prod μ).real S := by
    have sw : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
    exact congrArg ENNReal.toReal (law.trans (sw.measure_preimage m.nullMeasurableSet))
  have e : (fun x : Rows n p => observedCDF n p (fitted ν a x)) =
      fun x => μ.real ((Prod.mk x) ⁻¹' S) := by
    funext x
    exact observed_as_event n p (fitted ν a x)
  rw [cov,e]
  exact EmpiricalActual.slice_integral μ S m

omit [NeZero p] in
theorem reference_integrable (n p : ℕ) [NeZero p] (ν : ProbabilityMeasure ℝ)
    {a : ℝ} (ap : 0 < a) (au : a < 1) :
    Integrable (fun x => referenceCDF p (fitted ν a x)) (arrayLaw n p) := by
  have mono : Monotone (referenceCDF p) :=
    fun _ _ h => measureReal_mono (fun _ hx j => (hx j).trans h)
  apply (integrable_const (μ:=arrayLaw n p) (1:ℝ)).mono'
    (mono.measurable.comp (fitted_measurable ν ap au)).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    simp only [Function.comp_apply,referenceCDF,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one (μ:=iidNormal p) (s:=cube (fitted ν a x))

def rankBias (ν : ProbabilityMeasure ℝ) (n p : ℕ) [NeZero p] (a : ℝ) : ℝ :=
  (∫ x, referenceCDF p (fitted ν a x) ∂arrayLaw n p) - a

/-- The population approximation costs only log(ep)^2 / n, uniformly
in the random fitted radius. There is no restriction on the growth of p.
The signed bias of the fitted Gaussian rank is kept separate. -/
theorem coverage_minus_rankBias (hn : 2 ≤ n) (ν : ProbabilityMeasure ℝ)
    {a : ℝ} (ap : 0 < a) (au : a < 1) :
    |signedError ν n (gaussianRows p) a - rankBias ν n p a| ≤
      gaussianRectangleConstant * (ell p)^2 / (n:ℝ) := by
  obtain ⟨integ,cov⟩ := coverage_formula (p:=p) hn ν ap au
  have refi := reference_integrable n p ν ap au
  let μ := arrayLaw n p
  let C := gaussianRectangleConstant * (ell p)^2 / (n:ℝ)
  let f := fun x : Rows n p => observedCDF n p (fitted ν a x)
  let g := fun x : Rows n p => referenceCDF p (fitted ν a x)
  have point (x : Rows n p) : |f x - g x| ≤ C :=
    gaussian_all_rectangles_log_squared (by omega : 0 < n) (NeZero.pos p)
      (cube_rectangle (fitted ν a x))
  rw [signedError,rankBias,cov,sub_sub_sub_cancel_right,← integral_sub integ refi]
  change |∫ x, f x - g x ∂μ| ≤ C
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖f x - g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Rows n p, C ∂μ :=
      integral_mono (integ.sub refi).norm (integrable_const C)
        (fun x => by rw [Real.norm_eq_abs]; exact point x)
    _ = C := by rw [integral_const,measureReal_univ_eq_one,one_smul]

end SelfNormalized.WildCube.Gaussian
end

/-! ## Wild Deterministic -/

/-!
# Conditional CDF checks at deterministic thresholds

All lemmas here apply to dependent coordinates. They allow atoms in the
data and the weights. The same parent is used for fitting and testing.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube
open Experiments Specification EmpiricalCube

def wildCDF {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (t : ℝ) (x : Rows n p) : ℝ :=
  wild ν x {y | maximum .absolute y ≤ t}

def errSq {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (t u : ℝ) (x : Rows n p) : ℝ :=
  (wildCDF ν t x - u)^2

variable {n p : ℕ} [NeZero p]

theorem wildCDF_measurable (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    Measurable (wildCDF (n:=n) (p:=p) ν t) := by
  let N := Measure.pi (fun _ : Fin n => (ν : Measure ℝ))
  let f := fun z : Rows n p × (Fin n → ℝ) => weighted (centered z.1) z.2
  have mf : Measurable f := by unfold f weighted centered; fun_prop
  have E := measurableSet_le (TwoRunLaws.absolute_max_measurable.comp mf)
    (measurable_const (a:=t))
  exact (measurable_measure_prodMk_left (ν:=N) E).ennreal_toReal

theorem wildCDF_mem (ν : ProbabilityMeasure ℝ) (t : ℝ) (x : Rows n p) :
    wildCDF ν t x ∈ Icc (0:ℝ) 1 := by
  let N := Measure.pi (fun _ : Fin n => (ν : Measure ℝ))
  let E := {w : Fin n → ℝ | maximum .absolute (weighted (centered x) w) ≤ t}
  change N.real E ∈ Icc (0:ℝ) 1
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem errSq_integrable (μ : Measure (Rows n p)) [IsProbabilityMeasure μ]
    (ν : ProbabilityMeasure ℝ) (t u : ℝ) :
    Integrable (errSq ν t u) μ := by
  have m : Measurable (errSq (n:=n) (p:=p) ν t u) :=
    ((wildCDF_measurable ν t).sub_const u).pow_const 2
  apply (integrable_const (μ:=μ) ((1+|u|)^2)).mono' m.aestronglyMeasurable
  filter_upwards with x
  have e := wildCDF_mem ν t x
  rw [Real.norm_eq_abs,errSq,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add ((abs_of_nonneg e.1).trans_le e.2) le_rfl)) _

theorem wildCDF_mono (ν : ProbabilityMeasure ℝ) (x : Rows n p) :
    Monotone (fun t => wildCDF ν t x) := by
  intro s t h
  let N := Measure.pi (fun _ : Fin n => (ν : Measure ℝ))
  let E := fun v : ℝ => {w : Fin n → ℝ | maximum .absolute (weighted (centered x) w) ≤ v}
  change N.real (E s) ≤ N.real (E t)
  exact measureReal_mono (fun _ hw => le_trans hw h)

theorem cutoff_bracket (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {l r a : ℝ} (lo : wildCDF ν l x < a) (hi : a ≤ wildCDF ν r x) :
    l ≤ fitted ν a x ∧ fitted ν a x ≤ r := by
  let A := {t | a ≤ wildCDF ν t x}
  have lb : ∀ t ∈ A, l ≤ t := fun t ht => le_of_not_gt fun tl =>
    (not_le.mpr lo) (le_trans ht (wildCDF_mono ν x tl.le))
  exact ⟨le_csInf (show A.Nonempty from ⟨r,hi⟩) lb,csInf_le ⟨l,lb⟩ (show r ∈ A from hi)⟩

/-- The price is evaluated at two fixed thresholds l and r, selected before
the data. If the fitted cutoff escapes this bracket, at least one price is large. -/
def bracketCost {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (l r a d : ℝ)
    (x : Rows n p) : ℝ :=
  errSq ν l (a-d) x + errSq ν r (a+d) x

theorem bracket_or_cost (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (l r a : ℝ) {d : ℝ} (dp : 0 < d) :
    (l ≤ fitted ν a x ∧ fitted ν a x ≤ r) ∨ d^2 ≤ bracketCost ν l r a d x := by
  by_cases low : wildCDF ν l x < a
  · by_cases high : a ≤ wildCDF ν r x
    · exact Or.inl (cutoff_bracket ν x low high)
    · right
      unfold bracketCost errSq
      have h := pow_le_pow_left₀ dp.le
        (show d ≤ a+d-wildCDF ν r x by linarith) 2
      nlinarith only [h,sq_nonneg (wildCDF ν l x - (a-d))]
  · right
    unfold bracketCost errSq
    have h := pow_le_pow_left₀ dp.le (show d ≤ wildCDF ν l x - (a-d) by linarith) 2
    exact h.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Squared error at each deterministic threshold in the central reference band.
The bound concerns the mean square at a fixed t, with no supremum inside the integral. -/
def PointwiseMSE {n p : ℕ} [NeZero p] (μ : Measure (Rows n p)) (ν : ProbabilityMeasure ℝ)
    (H : ℝ → ℝ) (η ε : ℝ) : Prop :=
  ∀ t : ℝ, H t ∈ Icc (η/2) (1-η/2) → (∫ x, errSq ν t (H t) x ∂μ) ≤ ε^2

theorem bracket_cost_mean {μ : Measure (Rows n p)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure ℝ} {H : ℝ → ℝ} {η ε a d l r : ℝ}
    (mse : PointwiseMSE μ ν H η ε) (ha : a ∈ Icc η (1-η)) (dp : 0 < d) (ds : d ≤ η/2)
    (fl : H l = a-d) (fr : H r = a+d) :
    Integrable (bracketCost ν l r a d) μ ∧ (∫ x, bracketCost ν l r a d x ∂μ) ≤ 2*ε^2 := by
  have left := mse l ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have right := mse r ⟨by linarith [ha.1], by linarith [ha.2]⟩
  rw [fl] at left
  rw [fr] at right
  have i := errSq_integrable μ ν l (a-d)
  have j := errSq_integrable μ ν r (a+d)
  refine ⟨i.add j,?_⟩
  unfold bracketCost
  rw [integral_add i j]
  linarith


theorem bracket_cost_pos (ν : ProbabilityMeasure ℝ) (l r a d : ℝ) (x : Rows n p) :
    0 ≤ bracketCost ν l r a d x := add_nonneg (sq_nonneg _) (sq_nonneg _)

end SelfNormalized.WildCube
end

/-! ## Wild General -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube
open Experiments Specification EmpiricalCube
variable {n p : ℕ} [NeZero p]

/-- An unconditional two-threshold inequality. It requires no independence
between the original score and the threshold. Both tail errors are priced
by the actual mean square at deterministic radii. -/
theorem two_thresholds (P : RowLaw p) (ν : ProbabilityMeasure ℝ)
    (a l r : ℝ) {d : ℝ} (dp : 0 < d) :
    |signedError ν n P a| ≤
      max (a - rectangleMass P n (cube l)) (rectangleMass P n (cube r) - a) +
      (∫ x, bracketCost ν l r a d x ∂sample P n) / d^2 := by
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let price : Rows n p → ℝ := bracketCost ν l r a d
  let bad := {x | d^2 ≤ price x}
  let A := {x : Rows n p | wildSingle ν .absolute x a}
  let B := fun t : ℝ => {x : Rows n p | maximum .absolute x ≤ t}
  have price_i : Integrable price μ :=
    (errSq_integrable μ ν l (a-d)).add (errSq_integrable μ ν r (a+d))
  have mb : μ.real bad ≤ (∫ x, price x ∂μ) / d^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos dp),mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ (bracket_cost_pos ν l r a d)) price_i _
  have inc1 : B l ⊆ A ∪ bad := by
    intro x hx
    rcases bracket_or_cost ν x l r a dp with h|h
    · exact Or.inl (le_trans hx h.1)
    · exact Or.inr h
  have inc2 : A ⊆ B r ∪ bad := by
    intro x hx
    rcases bracket_or_cost ν x l r a dp with h|h
    · exact Or.inl (le_trans hx h.2)
    · exact Or.inr h
  have box (t) : rectangleMass P n (cube t) = μ.real (B t) := by
    have e : {x : Rows n p | (fun j => component x j) ∈ cube t} = B t := by
      ext x
      simp only [B,cube,mem_setOf_eq,maximum_le_iff,coordScore]
    exact congrArg μ.real e
  have low := (measureReal_mono (μ:=μ) inc1).trans (measureReal_union_le ..)
  have high := (measureReal_mono (μ:=μ) inc2).trans (measureReal_union_le ..)
  rw [box,box]
  change |μ.real A - a| ≤ max (a-μ.real (B l)) (μ.real (B r)-a) + (∫ x, price x ∂μ)/d^2
  apply abs_le.mpr
  constructor
  · linarith only [low,mb,le_max_left (a-μ.real (B l)) (μ.real (B r)-a)]
  · linarith only [high,mb,le_max_right (a-μ.real (B l)) (μ.real (B r)-a)]

/-- The pointwise mean-square estimate is an explicit additional input.
All other quantities come from the original fourth-moment assumptions.
The bound holds for each positive d at most η/2. -/
theorem dependent_coverage_from_mse {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
    (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
    ∀ ε d : ℝ, 0 < d → d ≤ η/2 →
      PointwiseMSE (sample P n) ν (fun t => gaussianBoundary A (cube t) 0) η ε →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤
        C * relaxed n p + d + 2*ε^2/d^2 := by
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_lo h.gap_hi
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data fac ε d dp ds mse
  apply (uniform_iff h.eta_pos h.eta_lt P).mpr
  intro a ha
  let l := factorRadius A (a-d)
  let r := factorRadius A (a+d)
  have fl : gaussianBoundary A (cube l) 0 = a-d :=
    reference_level P A data.std fac (half_pos h.eta_pos) ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have fr : gaussianBoundary A (cube r) 0 = a+d :=
    reference_level P A data.std fac (half_pos h.eta_pos) ⟨by linarith [ha.1],by linarith [ha.2]⟩
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have cost := (bracket_cost_mean (l:=l) (r:=r) mse ha dp ds fl fr).2
  have L := pop n p P A data fac l
  have R := pop n p P A data fac r
  rw [fl] at L
  rw [fr] at R
  apply (two_thresholds (n:=n) P ν a l r dp).trans
  exact add_le_add (max_le (by linarith [(abs_le.mp L).1]) (by linarith [(abs_le.mp R).2]))
    (div_le_div_of_nonneg_right cost (sq_nonneg _))

end SelfNormalized.WildCube
end

/-! ## Rank Integration -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube

/-- Integrating a second-moment tail in dyadic bands costs a constant,
even though the conditional estimates hold only pointwise in the radius. -/
theorem dyadic_first_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε : ℝ} (ep : 0 < ε)
    (Z : Ω → ℝ) (zm : Measurable Z) (zr : ∀ x, Z x ∈ Icc (0:ℝ) 1)
    (inc : ∀ d : ℝ, 0 < d →
      (∫ x, min (Z x) (2*d) - min (Z x) d ∂μ) ≤ 2*ε^2/d) :
    (∫ x, Z x ∂μ) ≤ 5*ε := by
  have integ (d : ℝ) (dp : 0 < d) : Integrable (fun x => min (Z x) d) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono'
      (zm.min measurable_const).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (zr x).1 dp.le)]
    exact (min_le_left ..).trans (zr x).2
  have aux (k : ℕ) :
      let d := ε * 2^k
      (∫ x, min (Z x) d ∂μ) ≤ 5*ε - 4*ε^2/d := by
    induction k with
    | zero =>
      simp only [pow_zero,mul_one]
      have h : (∫ x, min (Z x) ε ∂μ) ≤ ∫ _ : Ω, ε ∂μ :=
        integral_mono (integ ε ep) (integrable_const _) (fun _ => min_le_right ..)
      rw [integral_const,measureReal_univ_eq_one,one_smul] at h
      apply h.trans
      apply le_of_eq
      field_simp
      ring
    | succ k ih =>
      let d := ε * 2^k
      have dp : 0 < d := by unfold d; positivity
      have h := inc d dp
      rw [integral_sub (integ _ (by positivity)) (integ d dp)] at h
      change (∫ x, min (Z x) d ∂μ) ≤ 5*ε - 4*ε^2/d at ih
      have de : ε * 2^(k+1) = 2*d := by unfold d; ring
      rw [de]
      dsimp only
      have q : 4*ε^2/(2*d) = 4*ε^2/d - 2*ε^2/d := by ring
      rw [q]
      linarith only [h,ih]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<2)
  have deep : 1 ≤ ε * 2^k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ ep).mp hk).le
  have e : (fun x => min (Z x) (ε * 2^k)) = Z :=
    funext fun x => min_eq_left ((zr x).2.trans deep)
  have final := aux k
  dsimp only at final
  rw [e] at final
  exact final.trans (sub_le_self _ (by positivity))

open Experiments Specification
variable {n p : ℕ} [NeZero p]

/-- A monotone reference curve attaining every central level. -/
structure Reference (H : ℝ → ℝ) (η : ℝ) : Prop where
  mono : Monotone H
  range : ∀ t, H t ∈ Icc (0:ℝ) 1
  hits : ∀ b ∈ Icc (η/2) (1-η/2), ∃ t, H t = b

/-- This controls the displacement of the *rank*. It does not by itself
turn a random cutoff into a population probability. -/
theorem rank_displacement {μ : Measure (Rows n p)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure ℝ} {H : ℝ → ℝ} {η ε a : ℝ}
    (hp : 0 < η) (hu : η < 1/2) (ep : 0 < ε)
    (ref : Reference H η) (mse : PointwiseMSE μ ν H η ε) (ha : a ∈ Icc η (1-η)) :
    (∫ x, |H (fitted ν a x) - a| ∂μ) ≤ 10*ε/η := by
  let Z := fun x : Rows n p => (η/2) * |H (fitted ν a x) - a|
  have ap := hp.trans_le ha.1
  have au : a < 1 := by linarith [ha.2]
  have zm : Measurable Z := measurable_const.mul
    ((ref.mono.measurable.comp (fitted_measurable ν ap au)).sub_const _).abs
  have zupper (x : Rows n p) : Z x ≤ η/2 := by
    have r := ref.range (fitted ν a x)
    exact mul_le_of_le_one_right (by positivity)
      (abs_le.mpr ⟨by linarith [r.1],by linarith [r.2]⟩)
  have zr (x : Rows n p) : Z x ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold Z; positivity, (zupper x).trans (by linarith)⟩
  have dz : (∫ x, Z x ∂μ) ≤ 5*ε := by
    apply dyadic_first_moment μ ep Z zm zr
    intro d dp
    by_cases small : d ≤ η/2
    · obtain ⟨l,fl⟩ := ref.hits (a-d) ⟨by linarith [ha.1],by linarith [ha.2]⟩
      obtain ⟨r,fr⟩ := ref.hits (a+d) ⟨by linarith [ha.1],by linarith [ha.2]⟩
      obtain ⟨ci,cm⟩ := bracket_cost_mean mse ha dp small fl fr
      have point (x : Rows n p) :
          min (Z x) (2*d) - min (Z x) d ≤ bracketCost ν l r a d x / d := by
        by_cases zle : Z x ≤ d
        · rw [min_eq_left (show Z x ≤ 2*d by linarith),min_eq_left zle,sub_self]
          exact div_nonneg (bracket_cost_pos ..) dp.le
        · have cost : d^2 ≤ bracketCost ν l r a d x := by
            rcases bracket_or_cost ν x l r a dp with hit|bad
            · exfalso
              have rank : |H (fitted ν a x) - a| ≤ d :=
                abs_le.mpr ⟨by linarith only [ref.mono hit.1,fl],by linarith only [ref.mono hit.2,fr]⟩
              exact zle ((mul_le_of_le_one_left (abs_nonneg _) (show η/2 ≤ 1 by linarith)).trans rank)
            · exact bad
          rw [min_eq_right (le_of_not_ge zle)]
          apply le_trans _ ((le_div_iff₀ dp).mpr (by simpa [sq] using cost) :
            d ≤ bracketCost ν l r a d x / d)
          linarith [min_le_right (Z x) (2*d)]
      have it (t : ℝ) (tp : 0 < t) : Integrable (fun x => min (Z x) t) μ := by
        apply (integrable_const (μ:=μ) (1:ℝ)).mono'
          (zm.min measurable_const).aestronglyMeasurable
        filter_upwards with x
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (zr x).1 tp.le)]
        exact (min_le_left ..).trans (zr x).2
      calc
        _ ≤ ∫ x, bracketCost ν l r a d x / d ∂μ :=
          integral_mono ((it _ (by positivity : 0 < 2*d)).sub (it d dp)) (ci.div_const d) point
        _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right cm dp.le
    · have zero (x : Rows n p) : min (Z x) (2*d) - min (Z x) d = 0 := by
        rw [min_eq_left (show Z x ≤ 2*d by linarith [zupper x]),
            min_eq_left (show Z x ≤ d by linarith [zupper x]),sub_self]
      simp only [zero,integral_zero]
      positivity
  unfold Z at dz
  rw [integral_const_mul] at dz
  exact (le_div_iff₀ hp).mpr (by linarith)

end SelfNormalized.WildCube
end

/-! ## Gaussian Rank -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar EmpiricalCube
variable {n p : ℕ} [NeZero p]

theorem central_reference {η : ℝ} (hp : 0 < η) : Reference (referenceCDF p) η := by
  refine ⟨fun _ _ h => measureReal_mono (fun _ hx j => (hx j).trans h),
    fun t => ⟨measureReal_nonneg,measureReal_le_one⟩,?_⟩
  intro a ha
  let A := (1 : Matrix (Fin p) (Fin p) ℝ)
  have rank := (gaussian_cube_level A (by simp [A]) (half_pos hp)
    ((half_pos hp).trans_le ha.1) ha.2).2.2.2
  let t := factorRadius A a
  have eq : cube t = {z : Vec p | ‖A.mulVec z‖ ≤ t} := by
    ext z
    simp only [A,Matrix.one_mulVec,mem_setOf_eq]
    exact (pi_norm_le_iff_of_nonempty z).symm
  refine ⟨t,?_⟩
  rw [referenceCDF,eq]
  exact rank

/-- Independent Gaussian entries. This is a finite-sample implication for the
actual single wild algorithm, given a pointwise conditional CDF estimate. -/
theorem gaussian_coverage_from_mse (hn : 2 ≤ n) {ν : ProbabilityMeasure ℝ}
    {η ε : ℝ} (hp : 0 < η) (hu : η < 1/2) (ep : 0 < ε)
    (mse : PointwiseMSE (arrayLaw n p) ν (referenceCDF p) η ε) :
    uniformError (gaussianRows p) (wildSingle (n:=n) ν .absolute) η ≤
      gaussianRectangleConstant * (ell p)^2/(n:ℝ) + 10*ε/η := by
  apply (uniform_iff hp hu (gaussianRows p)).mpr
  intro a ha
  have ap := hp.trans_le ha.1
  have au : a < 1 := by linarith [ha.2]
  have cost := rank_displacement hp hu ep (central_reference hp) mse ha
  have bound : |rankBias ν n p a| ≤ 10*ε/η := by
    have eq : rankBias ν n p a =
        ∫ x, referenceCDF p (fitted ν a x) - a ∂arrayLaw n p := by
      rw [integral_sub (reference_integrable n p ν ap au) (integrable_const _),
        integral_const,measureReal_univ_eq_one,one_smul]
      rfl
    rw [eq,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    simp only [Real.norm_eq_abs]
    exact cost
  have tri := abs_sub_le (signedError ν n (gaussianRows p) a) (rankBias ν n p a) 0
  rw [sub_zero,sub_zero] at tri
  exact tri.trans (add_le_add (coverage_minus_rankBias hn ν ap au) bound)

end SelfNormalized.WildCube.Gaussian
end

/-! ## Gaussian Powers -/

/-! # Deterministic one-column representation of the wild CDF moments -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar
variable {n p : ℕ}

theorem slice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S : Set (X × Y)) (hS : MeasurableSet S) :
    Integrable (fun x => Q.real (Prod.mk x ⁻¹' S)) P ∧
    (P.prod Q).real S = ∫ x, Q.real (Prod.mk x ⁻¹' S) ∂P := by
  constructor
  · apply (integrable_const (μ:=P) (1:ℝ)).mono'
      (measurable_measure_prodMk_left hS).ennreal_toReal.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact measureReal_le_one (μ:=Q) (s:=Prod.mk x ⁻¹' S)
  · simp only [measureReal_def,Measure.prod_apply hS]
    exact (integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (ae_of_all _ (fun _ => measure_lt_top Q _))).symm

/-- For independent Gaussian columns, any common column test applied to the
p columns has acceptance probability equal to a p-th power. -/
theorem all_columns (n p : ℕ) (S : Set (Fin n → ℝ)) (ms : MeasurableSet S) :
    (arrayLaw n p).real {x | ∀ j, (fun i => x i j) ∈ S} =
      ((iidNormal n).real S)^p := by
  let T := (Set.univ : Set (Fin p)).pi (fun _ => S)
  have mt : MeasurableSet T := MeasurableSet.univ_pi (fun _ => ms)
  have eq : {x : Rows n p | ∀ j, (fun i => x i j) ∈ S} =
      (fun x : Rows n p => (fun j i => x i j)) ⁻¹' T := by
    ext x
    simp only [T,mem_preimage,mem_setOf_eq,mem_univ_pi]
  rw [eq]
  have law := (sample_transpose n p).measure_preimage mt.nullMeasurableSet
  change (arrayLaw n p) _ = Measure.pi (fun _ : Fin p => iidNormal n) T at law
  rw [measureReal_def,law]
  simp [T,Measure.pi_pi,measureReal_def]

def score (w z : Fin n → ℝ) : ℝ :=
  let r := fun i => w i * (z i - (∑ k, z k) / (n:ℝ))
  |(∑ i, r i) / √(∑ i, (r i)^2)|

def q (t : ℝ) (w : Fin n → ℝ) : ℝ :=
  (iidNormal n).real {z | score w z ≤ t}

def qMixed (s t : ℝ) (wv : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (iidNormal n).real {z | score wv.1 z ≤ s ∧ score wv.2 z ≤ t}

def qPair (t : ℝ) (wv : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ := qMixed t t wv

abbrev weights (ν : ProbabilityMeasure ℝ) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => (ν : Measure ℝ))

def passes [NeZero p] (t : ℝ) (x : Rows n p) (w : Fin n → ℝ) : Prop :=
  maximum .absolute (weighted (centered x) w) ≤ t

theorem passes_iff [NeZero p] (t : ℝ) (x : Rows n p) (w : Fin n → ℝ) :
    passes t x w ↔ ∀ j, score w (fun i => x i j) ≤ t := by
  rw [passes,maximum_le_iff]
  rfl

theorem passes_meas [NeZero p] (t : ℝ) :
    MeasurableSet {z : Rows n p × (Fin n → ℝ) | passes t z.1 z.2} := by
  let f := fun z : Rows n p × (Fin n → ℝ) => weighted (centered z.1) z.2
  have mf : Measurable f := by unfold f weighted centered; fun_prop
  exact measurableSet_le (TwoRunLaws.absolute_max_measurable.comp mf)
    (measurable_const (a:=t))

theorem score_meas (w : Fin n → ℝ) (t : ℝ) : MeasurableSet {z | score w z ≤ t} := by
  have m : Measurable (score w) := by unfold score; fun_prop
  exact measurableSet_le m measurable_const

theorem fixed_one [NeZero p] (t : ℝ) (w : Fin n → ℝ) :
    (arrayLaw n p).real {x | passes t x w} = q t w ^ p := by
  simp_rw [passes_iff]
  exact all_columns n p _ (score_meas w t)

theorem fixed_pair [NeZero p] (s t : ℝ) (w v : Fin n → ℝ) :
    (arrayLaw n p).real {x | passes s x w ∧ passes t x v} = qMixed s t (w,v) ^ p := by
  simp_rw [passes_iff,← forall_and]
  exact all_columns n p _ ((score_meas w s).inter (score_meas v t))

end SelfNormalized.WildCube.Gaussian
end

/-! ## Gaussian MSE -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar
variable {n p : ℕ} [NeZero p]

theorem switch {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S : Set (X × Y)) (hS : MeasurableSet S) :
    Integrable (fun x => Q.real (Prod.mk x ⁻¹' S)) P ∧
    (∫ x, Q.real (Prod.mk x ⁻¹' S) ∂P) = ∫ y, P.real {x | (x,y) ∈ S} ∂Q := by
  obtain ⟨i,e⟩ := slice P Q S hS
  have s : MeasurePreserving Prod.swap (Q.prod P) (P.prod Q) := Measure.measurePreserving_swap
  have b := (slice Q P _ (hS.preimage s.measurable)).2
  exact ⟨i,e.symm.trans ((congrArg ENNReal.toReal
    (s.measure_preimage hS.nullMeasurableSet)).symm.trans b)⟩

/-- First moment at one deterministic threshold. -/
theorem cdf_first (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    Integrable (wildCDF ν t) (arrayLaw n p) ∧
    (∫ x, wildCDF ν t x ∂arrayLaw n p) =
      ∫ w, (q t w)^p ∂weights ν n := by
  obtain ⟨i,e⟩ := switch (arrayLaw n p) (weights ν n) _ (passes_meas t)
  refine ⟨i,e.trans ?_⟩
  apply integral_congr_ae
  exact ae_of_all _ fun w => fixed_one t w

theorem switch_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T U : Set (X × Y)) (hT : MeasurableSet T) (hU : MeasurableSet U) :
    Integrable (fun x => Q.real (Prod.mk x ⁻¹' T) * Q.real (Prod.mk x ⁻¹' U)) P ∧
    (∫ x, Q.real (Prod.mk x ⁻¹' T) * Q.real (Prod.mk x ⁻¹' U) ∂P) =
       ∫ w : Y × Y, P.real {x | (x,w.1) ∈ T ∧ (x,w.2) ∈ U} ∂Q.prod Q := by
  let S := {z : X × (Y × Y) | (z.1,z.2.1) ∈ T ∧ (z.1,z.2.2) ∈ U}
  have m : MeasurableSet S :=
    (hT.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      (hU.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have eq : (fun x : X => Q.real (Prod.mk x ⁻¹' T) * Q.real (Prod.mk x ⁻¹' U)) =
      fun x => (Q.prod Q).real (Prod.mk x ⁻¹' S) := by
    funext x
    let A := Prod.mk x ⁻¹' T
    let B := Prod.mk x ⁻¹' U
    change Q.real A * Q.real B = (Q.prod Q).real (A ×ˢ B)
    rw [measureReal_prod_prod]
  rw [eq]
  exact switch P (Q.prod Q) S m

theorem cdf_product (ν : ProbabilityMeasure ℝ) (s t : ℝ) :
    Integrable (fun x => wildCDF ν s x * wildCDF ν t x) (arrayLaw n p) ∧
    (∫ x, wildCDF ν s x * wildCDF ν t x ∂arrayLaw n p) =
      ∫ wv, (qMixed s t wv)^p ∂(weights ν n).prod (weights ν n) := by
  obtain ⟨i,e⟩ := switch_product (arrayLaw n p) (weights ν n) _ _ (passes_meas s) (passes_meas t)
  refine ⟨i,e.trans ?_⟩
  apply integral_congr_ae
  exact ae_of_all _ fun wv => fixed_pair s t wv.1 wv.2

/-- An independent copy of the same multiplier vector squares a conditional
probability. Both copies use exactly the same centered observations. -/
theorem cdf_second (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    Integrable (fun x => (wildCDF ν t x)^2) (arrayLaw n p) ∧
    (∫ x, (wildCDF ν t x)^2 ∂arrayLaw n p) =
      ∫ wv, (qPair t wv)^p ∂(weights ν n).prod (weights ν n) := by
  simp only [sq]
  exact cdf_product ν t t

def columnError (ν : ProbabilityMeasure ℝ) (n p : ℕ) (t u : ℝ) : ℝ :=
  (∫ wv, (qPair t wv)^p ∂(weights ν n).prod (weights ν n)) -
    2*u*(∫ w, (q t w)^p ∂weights ν n) + u^2

/-- Exact identity. The right side uses one Gaussian column irrespective of p. -/
theorem mse_identity (ν : ProbabilityMeasure ℝ) (t u : ℝ) :
    (∫ x, errSq ν t u x ∂arrayLaw n p) = columnError ν n p t u := by
  obtain ⟨fi,fe⟩ := cdf_first (n:=n) (p:=p) ν t
  obtain ⟨si,se⟩ := cdf_second (n:=n) (p:=p) ν t
  have eq (x : Rows n p) :
      errSq ν t u x = (wildCDF ν t x)^2 - 2*u*(wildCDF ν t x) + u^2 := by
    unfold errSq
    ring
  simp_rw [eq]
  have prod : Integrable (fun x => 2*u*wildCDF ν t x) (arrayLaw n p) := fi.const_mul _
  have diff : Integrable (fun x => (wildCDF ν t x)^2 - 2*u*wildCDF ν t x) (arrayLaw n p) :=
    si.sub prod
  rw [integral_add diff (integrable_const _),
    integral_sub si prod,integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul,se,fe]
  rfl

theorem gaussian_coverage_from_columns (hn : 2 ≤ n) {ν : ProbabilityMeasure ℝ}
    {η ε : ℝ} (hp : 0 < η) (hu : η < 1/2) (ep : 0 < ε)
    (colBound : ∀ t : ℝ, referenceCDF p t ∈ Icc (η/2) (1-η/2) →
      columnError ν n p t (referenceCDF p t) ≤ ε^2) :
    uniformError (gaussianRows p) (wildSingle (n:=n) ν .absolute) η ≤
      gaussianRectangleConstant * (ell p)^2/(n:ℝ) + 10*ε/η := by
  apply gaussian_coverage_from_mse hn hp hu ep
  intro t ht
  rw [mse_identity]
  exact colBound t ht

end SelfNormalized.WildCube.Gaussian
end

/-! ## Gaussian Observed -/

/-! # Using the exact population law at the Gaussian benchmark -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar
variable {n p : ℕ} [NeZero p]

/-- Exact population probability of the cube, as a p-th power. -/
theorem observed_power (n p : ℕ) [NeZero p] (t : ℝ) :
    observedCDF n p t = ((iidNormal n).real (Student.selfRoot ⁻¹' Icc (-t) t))^p := by
  have hm : Measurable (Student.selfRoot (n:=n)) := by
    unfold Student.selfRoot Student.total Student.sumsq
    fun_prop
  rw [observed_as_event]
  simp_rw [cube_event]
  exact all_columns n p _ (measurableSet_Icc.preimage hm)

theorem observed_continuous (hn : 2 ≤ n) :
    ContinuousOn (observedCDF n p) (Ici 0) ∧ observedCDF n p 0 = 0 := by
  obtain ⟨c,_,dens⟩ := gaussian_selfroot_sphere_density hn
  let f := fun y => c*sphericalShape n y*ScalarEdgeworth.density y
  have i : Integrable f := by
    have one : 1 = ∫ y, f y := by
      simpa only [preimage_univ,measureReal_univ_eq_one,Measure.restrict_univ,f]
        using dens univ MeasurableSet.univ
    by_contra h
    rw [integral_undef h] at one
    norm_num at one
  let g := fun t : ℝ => ∫ y in (0:ℝ)..t, f y
  have cg : Continuous g := intervalIntegral.continuous_primitive
    (fun _ _ => i.intervalIntegrable) 0
  have eq (t : ℝ) (ht : 0 ≤ t) : observedCDF n p t = (g t - g (-t))^p := by
    rw [observed_power,dens _ measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (neg_le_self ht)]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (i.intervalIntegrable (a:=0) (b:=-t)) (i.intervalIntegrable (b:=t))
    exact congrArg (fun v : ℝ => v^p) ((eq_sub_iff_add_eq').mpr h)
  refine ⟨((cg.sub (cg.comp continuous_neg)).pow p).continuousOn.congr (fun t ht => eq t ht),?_⟩
  rw [eq 0 le_rfl,neg_zero,sub_self,zero_pow (NeZero.ne p)]

/-- The exact distribution of the observed maximum attains all central levels.
This avoids an approximation error of the same order as the signed limit. -/
theorem observed_reference (hn : 2 ≤ n) {η : ℝ} (hp : 0 < η) :
    Reference (observedCDF n p) η := by
  letI : NeZero n := ⟨by omega⟩
  refine ⟨?_,?_,?_⟩
  · intro t u tu
    rw [observed_as_event,observed_as_event]
    exact measureReal_mono (fun _ h => le_trans h tu)
  · intro t
    rw [observed_as_event]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  · intro a ha
    have full : observedCDF n p √n = 1 := by
      have eq : {x : Rows n p | maximum .absolute x ≤ √n} = univ :=
        Set.eq_univ_of_forall fun y => (abs_le.mp (EmpiricalTube.root_support .absolute y)).2
      rw [observed_as_event,eq,measureReal_univ_eq_one]
    obtain ⟨hc,hz⟩ := observed_continuous (p:=p) hn
    have hit := intermediate_value_Icc (sqrt_nonneg (n:ℝ)) (hc.mono Icc_subset_Ici_self)
    rw [full,hz] at hit
    obtain ⟨t,_,e⟩ := hit (show a ∈ Icc (0:ℝ) 1 from ⟨by linarith [ha.1],by linarith [ha.2]⟩)
    exact ⟨t,e⟩

end SelfNormalized.WildCube.Gaussian
end

/-! ## Signed Quantile -/

/-! # A signed inverse inequality, valid even for discontinuous fitted laws -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube
open Experiments Specification
variable {n p : ℕ} [NeZero p]

/-- Local oscillation of the difference between the fitted and reference CDFs.
Only reference ranks within η/4 of a enter the condition. -/
def LocalIncrement (ν : ProbabilityMeasure ℝ) (H : ℝ → ℝ)
    (η a t b : ℝ) (x : Rows n p) : Prop :=
  0 ≤ b ∧ ∀ s : ℝ, |H s - a| ≤ η/4 →
    |(wildCDF ν s x - H s) - (wildCDF ν t x - a)| ≤ b + (H s - a)^2/2

/-- A Lipschitz bound with a random slope costs only its square, plus
the additive error, in the local increment estimate. -/
theorem increment_of_slope {ν : ProbabilityMeasure ℝ} {H : ℝ → ℝ} {η a t b L : ℝ}
    {x : Rows n p} (bp : 0 ≤ b)
    (inc : ∀ s : ℝ, |H s - a| ≤ η/4 →
      |(wildCDF ν s x - H s) - (wildCDF ν t x - a)| ≤ b + L * |H s - a|) :
    LocalIncrement ν H η a t (b + L^2/2) x := by
  refine ⟨by positivity,fun s hs => (inc s hs).trans ?_⟩
  nlinarith [sq_nonneg (L - |H s - a|),sq_abs (H s - a)]

/-- The scalar bracket uses two radii with known reference ranks. -/
theorem inverse_bracket {ν : ProbabilityMeasure ℝ} {H : ℝ → ℝ}
    {η a t b d : ℝ} {x : Rows n p}
    (hu : η < 1/2) (ref : Reference H η) (ha : a ∈ Icc η (1-η))
    (inc : LocalIncrement ν H η a t b x)
    (err : |wildCDF ν t x - a| ≤ η/8)
    (big : 4*(b + (wildCDF ν t x-a)^2) < d) (small : d < η/8) :
    |H (fitted ν a x) - a + (wildCDF ν t x-a)| ≤ d := by
  let e := wildCDF ν t x - a
  change |e| ≤ η/8 at err
  change 4*(b + e^2) < d at big
  have dp : 0 < d := by linarith only [big,inc.1,sq_nonneg e]
  have dl : d^2 ≤ d/4 := by nlinarith [show d < 1/4 by linarith]
  have rng : -η/8 ≤ e ∧ e ≤ η/8 := by
    constructor <;> linarith [(abs_le.mp err).1,(abs_le.mp err).2]
  obtain ⟨l,fl⟩ := ref.hits (a-e-d) ⟨by linarith [ha.1,rng.2],by linarith [ha.2,rng.1]⟩
  obtain ⟨r,fr⟩ := ref.hits (a-e+d) ⟨by linarith [ha.1,rng.2],by linarith [ha.2,rng.1]⟩
  have local_bound (s : ℝ) (hs : |H s - a + e| ≤ d) :
      |(wildCDF ν s x - H s) - e| < d := by
    have near : |H s - a| ≤ η/4 := by
      calc
        |H s - a| = |(H s - a + e) - e| := by rw [add_sub_cancel_right]
        _ ≤ |H s - a + e| + |e| := abs_sub ..
        _ ≤ η/8 + η/8 := add_le_add (hs.trans small.le) err
        _ = η/4 := by ring
    apply (inc.2 s near).trans_lt
    have sq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at sq
    nlinarith only [sq,big,dl,dp,sq_nonneg (H s - a + 2*e)]
  have low : wildCDF ν l x < a := by
    have h := local_bound l (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [fl,(abs_lt.mp h).2]
  have high : a ≤ wildCDF ν r x := by
    have h := local_bound r (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [fr,(abs_lt.mp h).1]
  obtain ⟨le,ge⟩ := cutoff_bracket ν x low high
  change |H (fitted ν a x) - a + e| ≤ d
  exact abs_le.mpr ⟨by linarith only [ref.mono le,fl],by linarith only [ref.mono ge,fr]⟩

/-- Signed quantile error plus the CDF error at the fixed radius t.
The remaining error is quadratic apart from the local increment cost b.
The proof uses no density of the multiplier distribution. -/
theorem signed_inverse {ν : ProbabilityMeasure ℝ} {H : ℝ → ℝ} {η a t b : ℝ}
    {x : Rows n p} (hp : 0 < η) (hu : η < 1/2) (ref : Reference H η)
    (ha : a ∈ Icc η (1-η)) (inc : LocalIncrement ν H η a t b x) :
    |H (fitted ν a x) - a + (wildCDF ν t x - a)| ≤
      128/η^2 * (b + errSq ν t a x) := by
  let e := wildCDF ν t x - a
  let c := b + e^2
  let R := |H (fitted ν a x) - a + e|
  have cp : 0 ≤ c := add_nonneg inc.1 (sq_nonneg _)
  have rp : R ≤ 2 := by
    have h := ref.range (fitted ν a x)
    have w := wildCDF_mem ν t x
    unfold R e
    exact abs_le.mpr ⟨by linarith [h.1,w.1,ha.2],by linarith [h.2,w.2,ha.1]⟩
  change R ≤ 128/η^2 * c
  by_contra! lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos hp)] at lt
  have small : 64*c < η^2 := by nlinarith only [lt,mul_le_mul_of_nonneg_right rp (sq_nonneg η)]
  have eps : |e| ≤ η/8 := by
    have es : e^2 ≤ c := le_add_of_nonneg_left inc.1
    nlinarith only [sq_abs e,es,small,hp,abs_nonneg e]
  have rr : 4*c < R := by
    have hr : 0 ≤ R := abs_nonneg _
    have e1 : η^2 ≤ 1 := by nlinarith
    linarith only [lt,mul_le_mul_of_nonneg_left e1 hr,cp]
  have rc : 4*c < η/8 := by
    have comp : η^2 < 2*η := by rw [sq,mul_comm 2]; exact mul_lt_mul_of_pos_left (hu.trans (by norm_num)) hp
    have r1 := div_lt_div_of_pos_right (small.trans comp) (by norm_num : (0:ℝ)<16)
    convert r1 using 1 <;> ring
  obtain ⟨d,bd,ds⟩ := exists_between (lt_min rr rc)
  exact (not_le.mpr (lt_min_iff.mp ds).1)
    (inverse_bracket hu ref ha inc eps bd (lt_min_iff.mp ds).2)

end SelfNormalized.WildCube
end

/-! ## Signed Average -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube
open Experiments Specification
variable {n p : ℕ} [NeZero p]

/-- Signed inversion in expectation. No data splitting, stochastic independence,
or atomlessness is imposed here. The CDF term is averaged before taking its
absolute value. -/
theorem signed_rank_mean {μ : Measure (Rows n p)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure ℝ} {H : ℝ → ℝ} {η a t : ℝ}
    (hp : 0 < η) (hu : η < 1/2) (ref : Reference H η) (ha : a ∈ Icc η (1-η))
    {b : Rows n p → ℝ} (bi : Integrable b μ)
    (inc : ∀ᵐ x ∂μ, LocalIncrement ν H η a t (b x) x) :
    |((∫ x, H (fitted ν a x) ∂μ) - a) + ((∫ x, wildCDF ν t x ∂μ) - a)| ≤
      128/η^2 * ((∫ x, b x ∂μ) + ∫ x, errSq ν t a x ∂μ) := by
  have ap := hp.trans_le ha.1
  have au : a < 1 := by linarith [ha.2]
  have hi : Integrable (fun x => H (fitted ν a x)) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono'
      (ref.mono.measurable.comp (fitted_measurable ν ap au)).aestronglyMeasurable
    filter_upwards with x
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (ref.range _).1]
    exact (ref.range _).2
  have wi : Integrable (wildCDF ν t) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (wildCDF_measurable ν t).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (wildCDF_mem ν t x).1]
    exact (wildCDF_mem ν t x).2
  have ei := errSq_integrable μ ν t a
  have ai := integrable_const (μ:=μ) a
  have di : Integrable (fun x => H (fitted ν a x) - a) μ := hi.sub ai
  have fi : Integrable (fun x => wildCDF ν t x - a) μ := wi.sub ai
  have si : Integrable (fun x => b x + errSq ν t a x) μ := bi.add ei
  have q : |∫ x, H (fitted ν a x) - a + (wildCDF ν t x - a) ∂μ| ≤
      ∫ x, 128/η^2 * (b x + errSq ν t a x) ∂μ := by
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_ae (di.add fi).abs (si.const_mul _)
    filter_upwards [inc] with x hx
    exact signed_inverse hp hu ref ha hx
  rw [integral_add di fi,integral_sub hi ai,integral_sub wi ai,
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,integral_add bi ei] at q
  exact q

namespace Gaussian
open PositiveScalar

/-- Finite-sample signed comparison with a one-column formula. The centering
is the exact population law, so no Gaussian rectangle error is added. -/
theorem signed_coverage (hn : 2 ≤ n) {ν : ProbabilityMeasure ℝ}
    {η a t : ℝ} (hp : 0 < η) (hu : η < 1/2) (ha : a ∈ Icc η (1-η))
    {b : Rows n p → ℝ} (bi : Integrable b (arrayLaw n p))
    (inc : ∀ᵐ x ∂arrayLaw n p, LocalIncrement ν (observedCDF n p) η a t (b x) x) :
    |signedError ν n (gaussianRows p) a - (a - ∫ w, (q t w)^p ∂weights ν n)| ≤
      128/η^2 * ((∫ x, b x ∂arrayLaw n p) + columnError ν n p t a) := by
  have cov := (coverage_formula (n:=n) (p:=p) hn ν (hp.trans_le ha.1)
    (show a < 1 by linarith [ha.2])).2
  have h := signed_rank_mean hp hu (observed_reference hn hp) ha bi inc
  rw [← cov,(cdf_first ν t).2,mse_identity] at h
  rw [signedError,← neg_sub (∫ w, (q t w)^p ∂weights ν n) a,sub_neg_eq_add]
  exact h

/-- A version requiring a first-moment cancellation, a second-moment estimate
at one deterministic cutoff, and the expected local increment cost. -/
theorem coverage_at_rate (hn : 2 ≤ n) {ν : ProbabilityMeasure ℝ}
    {η a t r : ℝ} (hp : 0 < η) (hu : η < 1/2) (ha : a ∈ Icc η (1-η))
    (mean : |(∫ w, (q t w)^p ∂weights ν n) - a| ≤ r)
    (second : columnError ν n p t a ≤ r)
    {b : Rows n p → ℝ} (bi : Integrable b (arrayLaw n p))
    (inc : ∀ᵐ x ∂arrayLaw n p, LocalIncrement ν (observedCDF n p) η a t (b x) x)
    (cost : (∫ x, b x ∂arrayLaw n p) ≤ r) :
    |signedError ν n (gaussianRows p) a| ≤ (1+256/η^2)*r := by
  have h := signed_coverage hn hp hu ha bi inc
  let z := a - (∫ w, (q t w)^p ∂weights ν n)
  have tri := abs_sub_le (signedError ν n (gaussianRows p) a) z 0
  rw [sub_zero,sub_zero] at tri
  rw [abs_sub_comm] at mean
  apply tri.trans
  apply (add_le_add (h.trans (mul_le_mul_of_nonneg_left (add_le_add cost second)
    (by positivity))) mean).trans
  exact le_of_eq (by ring)

end Gaussian
end SelfNormalized.WildCube
end

/-! ## Grid Energy -/

/-! # A finite rank grid. Quantiles between the grid points need no smoothness. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube.Grid

/-- Squared centered increments on a uniform grid in rank, weighted by
inverse distance to the anchor. -/
def energy (m : ℕ) (h : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, 2 * (f (i+1) - f i - h)^2 / (((i:ℝ)+1)*h^2)

theorem energy_nonneg (m : ℕ) (h : ℝ) (f : ℕ → ℝ) : 0 ≤ energy m h f := by
  unfold energy
  exact Finset.sum_nonneg (fun i _ => by positivity)

theorem energy_le {k m : ℕ} (km : k ≤ m) (h : ℝ) (f : ℕ → ℝ) :
    energy k h f ≤ energy m h f := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono km) (fun i _ _ => by positivity)

theorem one_step (z w : ℝ) (wp : 0 < w) : |z| ≤ 2*z^2/w + w/8 := by
  rw [← sub_le_iff_le_add,le_div_iff₀ wp]
  nlinarith only [sq_nonneg (4*|z|-w),sq_abs z]

theorem control {m k : ℕ} (km : k ≤ m) {h : ℝ} (hp : 0 < h) (f : ℕ → ℝ) :
    |f k - f 0 - k*h| ≤ energy m h f + ((k:ℝ)*h)^2/8 := by
  suffices |f k - f 0 - k*h| ≤ energy k h f + ((k:ℝ)*h)^2/8 from
    this.trans (add_le_add (energy_le km h f) le_rfl)
  clear km
  induction k with
  | zero => simp [energy]
  | succ k ih =>
    have step := one_step (f (k+1) - f k - h) (((k:ℝ)+1)*h^2) (by positivity)
    have e : energy (k+1) h f = energy k h f +
        2*(f (k+1)-f k-h)^2/(((k:ℝ)+1)*h^2) := Finset.sum_range_succ _ _
    rw [e,Nat.cast_succ]
    have q : f (k+1) - f 0 - ((k:ℝ)+1)*h =
        (f k - f 0 - k*h) + (f (k+1)-f k-h) := by ring
    rw [q]
    apply (abs_add_le ..).trans
    linarith only [ih,step,show 0 ≤ (k:ℝ)*h^2 by positivity]

/-- Forward direction. The grid curve f need not be continuous. -/
theorem forward {m : ℕ} {h y w : ℝ} (hp : 0 < h) (hu : h ≤ 1)
    (yp : 0 ≤ y) (ym : y < m*h) (f : ℕ → ℝ)
    (sand : ∀ k ≤ m, ((k:ℝ)*h < y → f k ≤ w) ∧ (y < k*h → w ≤ f k)) :
    w - f 0 - y ≤ energy m h f + 2*h + y^2/2 ∧
    (0 < y → -(energy m h f + 2*h + y^2/2) ≤ w - f 0 - y) := by
  let k := ⌊y/h⌋₊
  have lo : (k:ℝ)*h ≤ y := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg yp hp.le))
  have hi : y < ((k:ℝ)+1)*h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (y/h))
  have km : k < m := by
    exact_mod_cast (lt_of_mul_lt_mul_right (lo.trans_lt ym) hp.le)
  constructor
  · have step : w ≤ f (k+1) := (sand _ km).2 (by simpa only [Nat.cast_succ] using hi)
    have c := (abs_le.mp (control km hp f)).2
    rw [Nat.cast_succ] at c
    have sq : (((k:ℝ)+1)*h)^2 ≤ 2*y^2+2*h^2 := by
      have r := pow_le_pow_left₀ (show 0 ≤ ((k:ℝ)+1)*h by positivity)
        (show ((k:ℝ)+1)*h ≤ y+h by linarith) 2
      nlinarith only [r,sq_nonneg (y-h)]
    have hh : h^2 ≤ h := by nlinarith
    linarith only [step,c,sq,hh,lo,hp,sq_nonneg y]
  · intro pos
    let j := k-1
    have jm : j ≤ m := (Nat.sub_le k 1).trans km.le
    have jl : (j:ℝ)*h < y := by
      by_cases kz : k = 0
      · simpa [j,kz] using pos
      have jlt : j < k := by unfold j; omega
      exact (mul_lt_mul_of_pos_right (by exact_mod_cast jlt : (j:ℝ) < k) hp).trans_le lo
    have ju : (k:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast (show k ≤ j+1 by unfold j; omega)
    have js := pow_le_pow_left₀ (by positivity) jl.le 2
    have step := (sand j jm).1 jl
    have c := (abs_le.mp (control jm hp f)).1
    linarith only [hi,js,step,c,mul_le_mul_of_nonneg_right ju hp.le,sq_nonneg y]

/-- Use one increasing and one decreasing grid. No uniqueness of the
reference quantiles is needed, including at the anchor. -/
theorem both {m : ℕ} {h y w : ℝ} (hp : 0 < h) (hu : h ≤ 1)
    (ym : |y| < m*h) (f g : ℕ → ℝ) (zero : g 0 = -f 0)
    (plus : ∀ k ≤ m, ((k:ℝ)*h < y → f k ≤ w) ∧ (y < k*h → w ≤ f k))
    (minus : ∀ k ≤ m, ((k:ℝ)*h < -y → g k ≤ -w) ∧ (-y < k*h → -w ≤ g k)) :
    |w - f 0 - y| ≤ energy m h f + energy m h g + 2*h + y^2/2 := by
  have ef := energy_nonneg m h f
  have eg := energy_nonneg m h g
  have pair := abs_lt.mp ym
  rcases lt_trichotomy y 0 with hneg|hz|hpos
  · have pos := neg_pos.mpr hneg
    obtain ⟨hi,lo⟩ := forward hp hu pos.le (by linarith [pair.1]) g minus
    exact abs_le.mpr ⟨by linarith only [hi,zero,ef],by linarith only [lo pos,zero,ef]⟩
  · have hi := (forward hp hu hz.ge pair.2 f plus).1
    have lo := (forward hp hu (by linarith) (by linarith [pair.1]) g minus).1
    exact abs_le.mpr ⟨by linarith only [lo,zero,ef],by linarith only [hi,eg]⟩
  · obtain ⟨hi,lo⟩ := forward hp hu hpos.le pair.2 f plus
    exact abs_le.mpr ⟨by linarith only [lo hpos,eg],by linarith only [hi,eg]⟩

end SelfNormalized.WildCube.Grid
end

/-! ## Grid Mean -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube.Grid
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem log_step {k : ℕ} (kp : 0 < k) : 1/((k:ℝ)+1) ≤ log ((k:ℝ)+1) - log k := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast kp
  have h := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)/(k+1) by positivity)
  rw [Real.log_div pos.ne' (by positivity)] at h
  have e : (k:ℝ)/(k+1) - 1 = -(1/((k:ℝ)+1)) := by field_simp
  rw [e] at h
  linarith

/-- A rank increment of size h has a squared error budget r h².
The harmonic weights cost only a single log of the number of intervals. -/
def Steps (μ : Measure Ω) (m : ℕ) (h r : ℝ) (F : ℕ → Ω → ℝ) : Prop :=
  ∀ i < m, Integrable (fun x => (F (i+1) x - F i x - h)^2) μ ∧
    (∫ x, (F (i+1) x - F i x - h)^2 ∂μ) ≤ r*h^2

theorem energy_mean {m : ℕ} {h r : ℝ} (hp : 0 < h) (rp : 0 ≤ r)
    {F : ℕ → Ω → ℝ} (steps : Steps μ m h r F) :
    Integrable (fun x => energy m h (fun i => F i x)) μ ∧
    (∫ x, energy m h (fun i => F i x) ∂μ) ≤ 2*r*(1+log m) := by
  induction m with
  | zero =>
    simp only [energy,Finset.range_zero,Finset.sum_empty,integrable_zero,integral_zero,
      Nat.cast_zero,Real.log_zero,add_zero,mul_one,true_and]
    positivity
  | succ m ih =>
    obtain ⟨ei,eb⟩ := ih (fun i hi => steps i (Nat.lt_succ_of_lt hi))
    obtain ⟨si,sb⟩ := steps m (Nat.lt_succ_self m)
    let z := fun x => 2*(F (m+1) x - F m x - h)^2/(((m:ℝ)+1)*h^2)
    have zi : Integrable z μ := (si.const_mul _).div_const _
    have zb : (∫ x, z x ∂μ) ≤ 2*r*(1/((m:ℝ)+1)) := by
      unfold z
      rw [integral_div,integral_const_mul]
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sb
        (show (0:ℝ) ≤ 2 by norm_num)) (show 0 ≤ ((m:ℝ)+1)*h^2 by positivity)).trans
      apply le_of_eq
      field_simp
      ring
    have e (x : Ω) : energy (m+1) h (fun i => F i x) =
        energy m h (fun i => F i x) + z x := Finset.sum_range_succ _ _
    simp_rw [e]
    refine ⟨ei.add zi,?_⟩
    rw [integral_add ei zi,Nat.cast_succ]
    rcases Nat.eq_zero_or_pos m with mz|mp
    · subst m
      simpa [energy] using zb
    · linarith only [eb,zb,mul_le_mul_of_nonneg_left (log_step mp)
        (show 0 ≤ 2*r by positivity)]

end SelfNormalized.WildCube.Grid
end

/-! ## Grid Rank -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube.Grid
open Experiments Specification
variable {n p m : ℕ} [NeZero p] {η h a r : ℝ} {ν : ProbabilityMeasure ℝ}
  {H R : ℝ → ℝ}

/-- A deterministic selection of reference levels. The selection is used at
finitely many points and needs no measurability as a function of the level. -/
def Levels (H R : ℝ → ℝ) (η : ℝ) : Prop :=
  ∀ u ∈ Icc (η/2) (1-η/2), H (R u) = u

theorem levels_exist (ref : Reference H η) : ∃ R, Levels H R η := by
  have ex (u : ℝ) : ∃ s : ℝ, u ∈ Icc (η/2) (1-η/2) → H s = u := by
    by_cases hu : u ∈ Icc (η/2) (1-η/2)
    · obtain ⟨s,e⟩ := ref.hits u hu
      exact ⟨s,fun _ => e⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  choose R hR using ex
  exact ⟨R,hR⟩

def up (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (a h : ℝ) (i : ℕ) (x : Rows n p) : ℝ :=
  wildCDF ν (R (a+i*h)) x

def down (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (a h : ℝ) (i : ℕ) (x : Rows n p) : ℝ :=
  -wildCDF ν (R (a-i*h)) x

def gridCost (ν : ProbabilityMeasure ℝ) (R : ℝ → ℝ) (a h : ℝ) (m : ℕ) (x : Rows n p) : ℝ :=
  energy m h (fun i => up ν R a h i x) + energy m h (fun i => down ν R a h i x) + 2*h

theorem local_of_grid (ep : 0 < η) (eu : η < 1/2) (hp : 0 < h)
    (mh : (m:ℝ)*h = η/2) (ha : a ∈ Icc η (1-η))
    (ref : Reference H η) (lev : Levels H R η) (ν : ProbabilityMeasure ℝ) (x : Rows n p) :
    LocalIncrement ν H η a (R a) (gridCost ν R a h m x) x := by
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.cast_zero,zero_mul] at mh; linarith)
  have hu : h ≤ 1 := by
    have q := le_mul_of_one_le_left hp.le (show 1 ≤ (m:ℝ) by exact_mod_cast mp)
    linarith
  refine ⟨add_nonneg (add_nonneg (energy_nonneg ..) (energy_nonneg ..))
    (by positivity),?_⟩
  intro s hs
  let f := fun i => up ν R a h i x
  let g := fun i => down ν R a h i x
  have f0 : f 0 = wildCDF ν (R a) x := by simp [f,up]
  have g0 : g 0 = -f 0 := by simp [g,down,f0]
  have bound (k : ℕ) (km : k ≤ m) : (k:ℝ)*h ≤ η/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast km : (k:ℝ) ≤ m) hp.le).trans_eq mh
  have pass (s t : ℝ) (st : H s < H t) : wildCDF ν s x ≤ wildCDF ν t x :=
    wildCDF_mono ν x (le_of_not_ge (fun ts => (not_le_of_gt st) (ref.mono ts)))
  have rel : |H s - a| < m*h := by linarith
  have main : |wildCDF ν s x - f 0 - (H s - a)| ≤ gridCost ν R a h m x + (H s - a)^2/2 := by
    apply both hp hu rel f g g0
    · intro k km
      have pos : 0 ≤ (k:ℝ)*h := by positivity
      have e := lev (a+k*h) ⟨by linarith [ha.1],by linarith [ha.2,bound k km]⟩
      exact ⟨fun h1 => pass _ _ (by linarith only [e,h1]),fun h2 =>
        pass _ _ (by linarith only [e,h2])⟩
    · intro k km
      have pos : 0 ≤ (k:ℝ)*h := by positivity
      have e := lev (a-k*h) ⟨by linarith [ha.1,bound k km],by linarith [ha.2]⟩
      exact ⟨fun h1 => neg_le_neg (pass _ _ (by linarith only [e,h1])),fun h2 =>
        neg_le_neg (pass _ _ (by linarith only [e,h2]))⟩
  rw [f0] at main
  rwa [show wildCDF ν s x - H s - (wildCDF ν (R a) x - a) =
      wildCDF ν s x - wildCDF ν (R a) x - (H s - a) by ring]

theorem price {μ : Measure (Rows n p)} [IsProbabilityMeasure μ] (hp : 0 < h) (rp : 0 ≤ r)
    (fp : Steps μ m h r (up ν R a h)) (fm : Steps μ m h r (down ν R a h)) :
    Integrable (gridCost ν R a h m) μ ∧
    (∫ x, gridCost ν R a h m x ∂μ) ≤ 4*r*(1+log m)+2*h := by
  obtain ⟨fi,fb⟩ := energy_mean hp rp fp
  obtain ⟨gi,gb⟩ := energy_mean hp rp fm
  refine ⟨(fi.add gi).add (integrable_const _),?_⟩
  have si : Integrable (fun x => energy m h (fun i => up ν R a h i x) +
      energy m h (fun i => down ν R a h i x)) μ := fi.add gi
  unfold gridCost
  rw [integral_add si (integrable_const _),integral_add fi gi,integral_const,
    measureReal_univ_eq_one,one_smul]
  linarith only [fb,gb]

theorem signed_rank_grid {μ : Measure (Rows n p)} [IsProbabilityMeasure μ]
    (ep : 0 < η) (eu : η < 1/2) (hp : 0 < h) (rp : 0 ≤ r)
    (mh : (m:ℝ)*h = η/2) (ha : a ∈ Icc η (1-η))
    (ref : Reference H η) (lev : Levels H R η)
    (fp : Steps μ m h r (up ν R a h)) (fm : Steps μ m h r (down ν R a h)) :
    |((∫ x, H (fitted ν a x) ∂μ) - a) + ((∫ x, wildCDF ν (R a) x ∂μ) - a)| ≤
      128/η^2 * (4*r*(1+log m)+2*h + ∫ x, errSq ν (R a) a x ∂μ) := by
  obtain ⟨bi,bc⟩ := price hp rp fp fm
  exact (signed_rank_mean ep eu ref ha bi (ae_of_all _
    (local_of_grid ep eu hp mh ha ref lev ν))).trans
      (mul_le_mul_of_nonneg_left (add_le_add bc le_rfl) (by positivity))

end SelfNormalized.WildCube.Grid
end

/-! ## Interval Price -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Gaussian
open Experiments Specification PositiveScalar Grid
variable {n p m : ℕ} [NeZero p] {η a h r : ℝ} {ν : ProbabilityMeasure ℝ} {R : ℝ → ℝ}

/-- M and J integrate one-column probabilities raised to the p-th power. -/
def M (ν : ProbabilityMeasure ℝ) (n p : ℕ) (t : ℝ) :=
  ∫ w, (q t w)^p ∂weights ν n

def J (ν : ProbabilityMeasure ℝ) (n p : ℕ) (s t : ℝ) :=
  ∫ wv, (qMixed s t wv)^p ∂(weights ν n).prod (weights ν n)

/-- The squared discrepancy in the mass of a single interval. -/
def intervalError (ν : ProbabilityMeasure ℝ) (n p : ℕ) (s t h : ℝ) : ℝ :=
  J ν n p t t + J ν n p s s - 2*J ν n p s t - 2*h*(M ν n p t-M ν n p s) + h^2

theorem interval_identity (ν : ProbabilityMeasure ℝ) (s t h : ℝ) :
    Integrable (fun x => (wildCDF ν t x - wildCDF ν s x - h)^2) (arrayLaw n p) ∧
    (∫ x, (wildCDF ν t x - wildCDF ν s x - h)^2 ∂arrayLaw n p) =
      intervalError ν n p s t h := by
  obtain ⟨ti,te⟩ := cdf_first (n:=n) (p:=p) ν t
  obtain ⟨si,se⟩ := cdf_first (n:=n) (p:=p) ν s
  obtain ⟨tti,tte⟩ := cdf_second (n:=n) (p:=p) ν t
  obtain ⟨ssi,sse⟩ := cdf_second (n:=n) (p:=p) ν s
  obtain ⟨sti,ste⟩ := cdf_product (n:=n) (p:=p) ν s t
  let μ := arrayLaw n p
  let f := wildCDF (n:=n) (p:=p) ν t
  let g := wildCDF (n:=n) (p:=p) ν s
  have i1 : Integrable (fun x => (f x)^2 + (g x)^2) μ := tti.add ssi
  have i2 : Integrable (fun x => 2*(g x*f x)) μ := sti.const_mul _
  have i3 : Integrable (fun x => f x-g x) μ := ti.sub si
  have i4 : Integrable (fun x => 2*h*(f x-g x)) μ := i3.const_mul _
  have i5 : Integrable (fun x => (f x)^2+(g x)^2-2*(g x*f x)) μ := i1.sub i2
  have i6 : Integrable (fun x => (f x)^2+(g x)^2-2*(g x*f x)-2*h*(f x-g x)) μ := i5.sub i4
  have eq (x : Rows n p) : (wildCDF ν t x - wildCDF ν s x - h)^2 =
      (f x)^2+(g x)^2-2*(g x*f x)-2*h*(f x-g x)+h^2 := by
    change (f x - g x - h)^2 = _
    ring
  simp_rw [eq]
  refine ⟨i6.add (integrable_const _),?_⟩
  rw [integral_add i6 (integrable_const _),integral_sub i5 i4,integral_sub i1 i2,
    integral_const_mul,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  unfold f g
  rw [integral_add tti ssi,integral_sub ti si,tte,sse,ste,te,se]
  rfl

/-- All conditions refer to deterministic thresholds. The anchor and each
adjacent pair of thresholds enter only through the one-column integrals. -/
structure GridTest (ν : ProbabilityMeasure ℝ) (n p m : ℕ) (R : ℝ → ℝ)
    (a h r : ℝ) : Prop where
  above : ∀ i < m, intervalError ν n p (R (a+i*h)) (R (a+((i:ℝ)+1)*h)) h ≤ r*h^2
  below : ∀ i < m, intervalError ν n p (R (a-((i:ℝ)+1)*h)) (R (a-i*h)) h ≤ r*h^2

theorem GridTest.steps (test : GridTest ν n p m R a h r) :
    Steps (arrayLaw n p) m h r (up ν R a h) ∧ Steps (arrayLaw n p) m h r (down ν R a h) := by
  constructor
  · intro i hi
    unfold up
    rw [Nat.cast_succ]
    obtain ⟨integ,e⟩ := interval_identity (n:=n) (p:=p) ν (R (a+i*h)) (R (a+((i:ℝ)+1)*h)) h
    exact ⟨integ,e.trans_le (test.above i hi)⟩
  · intro i hi
    unfold down
    simp only [Nat.cast_succ,neg_sub_neg]
    obtain ⟨integ,e⟩ := interval_identity (n:=n) (p:=p) ν (R (a-((i:ℝ)+1)*h)) (R (a-i*h)) h
    exact ⟨integ,e.trans_le (test.below i hi)⟩

/-- Signed finite-sample control without a random cutoff on the right. -/
theorem signed_grid (hn : 2 ≤ n) (ep : 0 < η) (eu : η < 1/2)
    (hp : 0 < h) (rp : 0 ≤ r) (mh : (m:ℝ)*h = η/2) (ha : a ∈ Icc η (1-η))
    (lev : Levels (observedCDF n p) R η) (test : GridTest ν n p m R a h r) :
    |signedError ν n (gaussianRows p) a - (a - M ν n p (R a))| ≤
      128/η^2 * (4*r*(1+log m)+2*h + columnError ν n p (R a) a) := by
  have eq := signed_rank_grid ep eu hp rp mh ha (observed_reference hn ep) lev
    test.steps.1 test.steps.2
  have cov := (coverage_formula (p:=p) hn ν (ep.trans_le ha.1)
    (show a < 1 by linarith [ha.2])).2
  rw [← cov,(cdf_first ν (R a)).2,mse_identity] at eq
  rw [signedError,← neg_sub (M ν n p (R a)) a,sub_neg_eq_add]
  exact eq

end SelfNormalized.WildCube.Gaussian
end

/-! ## Endpoint -/

/-! # Same-sample dependence measured at fixed endpoints -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube.Endpoint

open Classical in
def tick (A : Prop) : ℝ := if A then 1 else 0

theorem yes {A : Prop} (h : A) : tick A = 1 := by simp [tick,h]
theorem no {A : Prop} (h : ¬ A) : tick A = 0 := by simp [tick,h]
theorem tick_le {A B : Prop} (h : A → B) : tick A ≤ tick B := by
  by_cases ha : A
  · rw [yes ha,yes (h ha)]
  · rw [no ha]; unfold tick; split <;> norm_num

theorem tick_I (A : Prop) : tick A ∈ Icc (0:ℝ) 1 := by
  unfold tick; split <;> constructor <;> norm_num

def sums (m : ℕ) (P K : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, (P (i+1) - P i)*K (i+j)

/-- Telescoping keeps the population CDF error outside the sum over cells. -/
theorem truncate {m : ℕ} {P K : ℕ → ℝ} {v u : ℝ}
    (mono : ∀ i < m, P i ≤ P (i+1)) (start : 0 ≤ P 0)
    (u0 : 0 ≤ u) (vm : v ≤ P m)
    (up : ∀ i < m, K i = 0 ∨ (K i = 1 ∧ P (i+1) ≤ u))
    (low : ∀ i < m, K (i+1) = 1 ∨ (K (i+1) = 0 ∧ v ≤ P i)) :
    sums m P K 0 ≤ u ∧ v-P 0 ≤ sums m P K 1 := by
  have cut (z : ℝ) : (∑ i ∈ Finset.range m, (min (P (i+1)) z - min (P i) z)) =
      min (P m) z - min (P 0) z := Finset.sum_range_sub (fun i => min (P i) z) m
  constructor
  · apply le_trans _ (show min (P m) u - min (P 0) u ≤ u from
      (sub_le_self _ (le_min start u0)).trans (min_le_right ..))
    rw [← cut]
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    rcases up i h with z|⟨o,f⟩
    · simp only [Nat.add_zero]
      rw [z,mul_zero]
      exact sub_nonneg.mpr (min_le_min (mono i h) le_rfl)
    · simp only [Nat.add_zero]
      rw [o,mul_one,min_eq_left f,min_eq_left ((mono i h).trans f)]
  · apply le_trans (show v-P 0 ≤ min (P m) v - min (P 0) v by
      rw [min_eq_right vm]; exact sub_le_sub_left (min_le_left ..) _)
    rw [← cut]
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    rcases low i h with o|⟨z,f⟩
    · rw [o,mul_one]
      rcases le_total (P i) v with l|l
      · rw [min_eq_left l]
        exact sub_le_sub_right (min_le_left ..) _
      · rw [min_eq_right l,min_eq_right (l.trans (mono i h)),sub_self]
        exact sub_nonneg.mpr (mono i h)
    · rw [z,mul_zero,min_eq_right f,min_eq_right (f.trans (mono i h)),sub_self]

theorem decisions {m : ℕ} {Y K : ℕ → ℝ} {A : ℝ}
    (mono : ∀ i < m, Y i ≤ Y (i+1)) (range : ∀ i, Y i ∈ Icc (0:ℝ) 1)
    (atom : A = 0 ∨ A = 1)
    (links : ∀ i ≤ m, (K i = 0 ∧ A ≤ Y i) ∨ (K i = 1 ∧ Y i ≤ A)) :
    sums m Y K 1 ≤ A ∧ A ≤ sums m Y K 0 + Y 0 + (1-Y m) := by
  have identity : (∑ i ∈ Finset.range m, (Y (i+1)-Y i)*A) = (Y m-Y 0)*A := by
    rw [← Finset.sum_mul,Finset.sum_range_sub]
  have bd (i : ℕ) : Y i ≤ 1 := (range i).2
  have ar : A ∈ Icc (0:ℝ) 1 := by rcases atom with h|h <;> rw [h] <;> constructor <;> norm_num
  constructor
  · calc
      _ ≤ ∑ i ∈ Finset.range m, (Y (i+1)-Y i)*A := by
        apply Finset.sum_le_sum
        intro i hi
        have h := Finset.mem_range.mp hi
        rcases links (i+1) h with ⟨z,_⟩|⟨o,l⟩
        · rw [z,mul_zero]
          exact mul_nonneg (sub_nonneg.mpr (mono i h)) ar.1
        · rw [o,mul_one]
          rcases atom with az|ao
          · rw [az,mul_zero]
            linarith [l,(range i).1]
          · rw [ao,mul_one]
      _ ≤ A := by
        rw [identity]
        exact mul_le_of_le_one_left ar.1 (by linarith [(range 0).1,bd m])
  · have maj : (∑ i ∈ Finset.range m, (Y (i+1)-Y i)*A) ≤ sums m Y K 0 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      rcases links i h.le with ⟨z,l⟩|⟨o,_⟩
      · simp only [Nat.add_zero]
        rw [z,mul_zero]
        rcases atom with az|ao
        · rw [az,mul_zero]
        · rw [ao,mul_one]
          linarith [bd (i+1)]
      · simp only [Nat.add_zero]
        rw [o]
        exact mul_le_mul_of_nonneg_left ar.2 (sub_nonneg.mpr (mono i h))
    rw [identity] at maj
    have q := mul_le_mul_of_nonneg_left ar.2 (show 0 ≤ 1 - Y m + Y 0 by
      linarith [(range 0).1,bd m])
    linarith only [q,maj]

end SelfNormalized.WildCube.Endpoint
end

/-! ## Endpoint Law -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube.Endpoint
open Experiments Specification EmpiricalCube

theorem tick_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Prop) (ma : MeasurableSet {x | A x}) :
    Integrable (fun x => tick (A x)) μ ∧ (∫ x, tick (A x) ∂μ) = μ.real {x | A x} := by
  have eq : (fun x => tick (A x)) = {x | A x}.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases h : A x <;> simp [tick,h]
  rw [eq,integral_indicator ma,setIntegral_const,smul_eq_mul,mul_one]
  exact ⟨(integrable_const _).indicator ma,rfl⟩

variable {n p m : ℕ} [NeZero p] {ν : ProbabilityMeasure ℝ} {a : ℝ}
def Y (s : ℕ → ℝ) (x : Rows n p) (i : ℕ) : ℝ :=
  tick (maximum .absolute x ≤ s i)
def K (ν : ProbabilityMeasure ℝ) (a : ℝ) (s : ℕ → ℝ) (x : Rows n p) (i : ℕ) : ℝ :=
  tick (wildCDF ν (s i) x < a)

def F (P : RowLaw p) (n : ℕ) (s : ℕ → ℝ) (i : ℕ) := rectangleMass P n (cube (s i))

theorem original (s : ℕ → ℝ) (P : RowLaw p) (n i : ℕ) :
    Integrable (fun x => Y s x i) (sample P n) ∧
    (∫ x, Y s x i ∂sample P n) = F P n s i := by
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have e : {x : Rows n p | maximum .absolute x ≤ s i} =
      {x : Rows n p | (fun j => component x j) ∈ cube (s i)} := by
    ext x
    simp only [cube,mem_setOf_eq,maximum_le_iff,coordScore]
  obtain ⟨a,b⟩ := tick_int (sample P n) (fun x => maximum .absolute x ≤ s i)
    (measurableSet_le TwoRunLaws.absolute_max_measurable measurable_const)
  exact ⟨a,b.trans (congrArg (sample P n).real e)⟩

theorem rank_test [NeZero n] (ν : ProbabilityMeasure ℝ) (ap : 0 < a) (au : a < 1)
    (x : Rows n p) (s : ℕ → ℝ) (i : ℕ) :
    (K ν a s x i = 0 ∧ fitted ν a x ≤ s i) ∨
    (K ν a s x i = 1 ∧ s i ≤ fitted ν a x) := by
  let H := {z | a ≤ wildCDF ν z x}
  by_cases h : wildCDF ν (s i) x < a
  · refine Or.inr ⟨yes h,?_⟩
    have high : a ≤ wildCDF ν (√n) x := by
      have full : {y : Rows n p | maximum .absolute y ≤ √n} = univ :=
        Set.eq_univ_of_forall fun y => (abs_le.mp (EmpiricalTube.root_support .absolute y)).2
      simpa [wildCDF,full,wild] using au.le
    exact (cutoff_bracket ν x h high).1
  · refine Or.inl ⟨no h,?_⟩
    have low : BddBelow H := by
      refine ⟨-√n,?_⟩
      intro z hz
      by_contra! neg
      have empty : {y : Rows n p | maximum .absolute y ≤ z} = ∅ := by
        ext y
        exact iff_of_false (fun h => (not_le.mpr neg)
          ((abs_le.mp (EmpiricalTube.root_support .absolute y)).1.trans h)) id
      change a ≤ wild ν x {y | maximum .absolute y ≤ z} at hz
      simp [empty,wild] at hz
      exact (not_le.mpr ap) hz
    exact csInf_le low (show s i ∈ H from le_of_not_gt h)

theorem sample_bounds [NeZero n] (ν : ProbabilityMeasure ℝ) (ap : 0 < a) (au : a < 1)
    (x : Rows n p) {s : ℕ → ℝ} (ordered : ∀ i < m, s i ≤ s (i+1)) :
    sums m (Y s x) (K ν a s x) 1 ≤ tick (wildSingle ν .absolute x a) ∧
    tick (wildSingle ν .absolute x a) ≤
      sums m (Y s x) (K ν a s x) 0 + Y s x 0 + (1-Y s x m) := by
  apply decisions (Y:=Y s x) (K:=K ν a s x) (A:=tick (wildSingle ν .absolute x a))
    (m:=m) (fun i hi => tick_le (fun h => le_trans h (ordered i hi))) (fun _ => tick_I _)
  · by_cases e : wildSingle ν .absolute x a
    · exact Or.inr (yes e)
    · exact Or.inl (no e)
  · intro i _
    rcases rank_test ν ap au x s i with ⟨z,lo⟩|⟨o,hi⟩
    · exact Or.inl ⟨z,tick_le (fun h => le_trans ((accept_iff ..).mp h) lo)⟩
    · exact Or.inr ⟨o,tick_le (fun h => (accept_iff ..).mpr (le_trans h hi))⟩

/-- Signed sum of covariances of observed cell indicators with tests of
the fitted CDF at the corresponding deterministic left or right endpoint. -/
def dependence (P : RowLaw p) (ν : ProbabilityMeasure ℝ) (n m : ℕ)
    (a : ℝ) (s : ℕ → ℝ) (j : ℕ) :=
  (∫ x, sums m (Y s x) (K ν a s x) j ∂sample P n) -
  (∫ x, sums m (F P n s) (K ν a s x) j ∂sample P n)

theorem sums_int (P : RowLaw p) (ν : ProbabilityMeasure ℝ) (n m : ℕ)
    (a : ℝ) (s : ℕ → ℝ) (j : ℕ) :
    Integrable (fun x => sums m (Y s x) (K ν a s x) j) (sample P n) ∧
    Integrable (fun x => sums m (F P n s) (K ν a s x) j) (sample P n) := by
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have event (i : ℕ) : MeasurableSet {x : Rows n p | wildCDF ν (s i) x < a} :=
    measurableSet_lt (wildCDF_measurable ..) measurable_const
  have it (i : ℕ) (g : Rows n p → ℝ) (ig : Integrable g μ) :
      Integrable (fun x => g x * K ν a s x i) μ := by
    have eq : (fun x => g x * K ν a s x i) =
        {x | wildCDF ν (s i) x < a}.indicator g := by
      funext x
      by_cases e : wildCDF ν (s i) x < a
      · simp [K,tick,e]
      · simp [K,tick,e]
    rw [eq]
    exact ig.indicator (event i)
  constructor
  · unfold sums
    apply integrable_finset_sum
    intro i _
    exact it _ _ ((original s P n (i+1)).1.sub (original s P n i).1)
  · unfold sums
    apply integrable_finset_sum
    intro i _
    exact it _ _ (integrable_const _)

end SelfNormalized.WildCube.Endpoint
end

/-! ## Endpoint Bound -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube.Endpoint
open Experiments Specification EmpiricalCube
variable {n p m : ℕ} [NeZero p] {ν : ProbabilityMeasure ℝ} {a d δ : ℝ}
  {s : ℕ → ℝ} {H : ℝ → ℝ} {P : RowLaw p}

structure Mesh (H : ℝ → ℝ) (s : ℕ → ℝ) (m : ℕ) (d : ℝ) : Prop where
  pos : 0 ≤ d
  mono : Monotone H
  range : ∀ z, H z ∈ Icc (0:ℝ) 1
  start : H (s 0) ≤ d
  last : 1-d ≤ H (s m)
  ordered : ∀ i < m, s i ≤ s (i+1)
  gap : ∀ i < m, H (s (i+1)) ≤ H (s i)+d

omit [NeZero p] in
theorem population_mono (P : RowLaw p) (n : ℕ) {s t : ℝ} (st : s ≤ t) :
    rectangleMass P n (cube s) ≤ rectangleMass P n (cube t) := by
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  change (sample P n).real {x | (fun j => component x j) ∈ cube s} ≤
    (sample P n).real {x | (fun j => component x j) ∈ cube t}
  exact measureReal_mono (fun _ hx j => (hx j).trans st)

theorem product_bounds [NeZero n] (ap : 0 < a) (au : a < 1)
    (mesh : Mesh H s m d) (pop : ∀ i ≤ m, |F P n s i - H (s i)| ≤ δ)
    (ν : ProbabilityMeasure ℝ) (x : Rows n p) :
    sums m (F P n s) (K ν a s x) 0 ≤ H (fitted ν a x)+(d+δ) ∧
    H (fitted ν a x)-(d+δ)-F P n s 0 ≤ sums m (F P n s) (K ν a s x) 1 := by
  have dp := mesh.pos
  have ep := (abs_nonneg _).trans (pop m le_rfl)
  have h := mesh.range (fitted ν a x)
  apply truncate
  · exact fun i hi => population_mono P n (mesh.ordered i hi)
  · exact measureReal_nonneg
  · linarith [h.1]
  · linarith [h.2,mesh.last,(abs_le.mp (pop m le_rfl)).1]
  · intro i hi
    rcases rank_test ν ap au x s i with ⟨z,_⟩|⟨o,w⟩
    · exact Or.inl z
    · exact Or.inr ⟨o,by linarith only [mesh.mono w,mesh.gap i hi,(abs_le.mp (pop _ hi)).2]⟩
  · intro i hi
    rcases rank_test ν ap au x s (i+1) with ⟨z,w⟩|⟨o,_⟩
    · exact Or.inr ⟨z,by linarith only [mesh.mono w,mesh.gap i hi,(abs_le.mp (pop i hi.le)).1]⟩
    · exact Or.inl o

def cost (P : RowLaw p) (ν : ProbabilityMeasure ℝ) (n m : ℕ) (a : ℝ) (s : ℕ → ℝ) : ℝ :=
  max |dependence P ν n m a s 0| |dependence P ν n m a s 1|

/-- Uniform population error is charged only a constant number of times.
The remaining dependence term is a signed sum of covariances at fixed
radii. No fitted quantile occurs in those covariance sums. -/
theorem same_sample [NeZero n] (ap : 0 < a) (au : a < 1)
    (mesh : Mesh H s m d) (pop : ∀ i ≤ m, |F P n s i - H (s i)| ≤ δ)
    (ν : ProbabilityMeasure ℝ) :
    |coverage P (wildSingle (n:=n) ν .absolute) a -
       ∫ x, H (fitted ν a x) ∂sample P n| ≤ 3*(d+δ) + cost P ν n m a s := by
  let μ := sample P n
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let A := fun x : Rows n p => tick (wildSingle ν .absolute x a)
  let B := fun x : Rows n p => H (fitted ν a x)
  let U := fun j (x : Rows n p) => sums m (Y s x) (K ν a s x) j
  let V := fun j (x : Rows n p) => sums m (F P n s) (K ν a s x) j
  have ai : Integrable A μ ∧ (∫ x, A x ∂μ) = coverage P (wildSingle (n:=n) ν .absolute) a :=
    tick_int μ (fun x => wildSingle ν .absolute x a) (accept_measurable ν ap au)
  have bi : Integrable B μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono'
      (mesh.mono.measurable.comp (fitted_measurable ν ap au)).aestronglyMeasurable
    filter_upwards with x
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (mesh.range _).1]
    exact (mesh.range _).2
  have ui (j : ℕ) : Integrable (U j) μ := (sums_int P ν n m a s j).1
  have vi (j : ℕ) : Integrable (V j) μ := (sums_int P ν n m a s j).2
  obtain ⟨zi,ze⟩ := original s P n 0
  obtain ⟨mi,me⟩ := original s P n m
  have cm (t : ℝ) : (∫ _ : Rows n p, t ∂μ) = t := by
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  have lower : (∫ x, U 1 x ∂μ) ≤ ∫ x, A x ∂μ := integral_mono (ui 1) ai.1
    (fun x => (sample_bounds ν ap au x mesh.ordered).1)
  have upper : (∫ x, A x ∂μ) ≤ (∫ x, U 0 x ∂μ) + F P n s 0 + (1-F P n s m) := by
    have t : Integrable (fun x => U 0 x + Y s x 0) μ := (ui 0).add zi
    have v : Integrable (fun x => 1 - Y s x m) μ := (integrable_const _).sub mi
    rw [← ze,← me]
    change _ ≤ (∫ x, U 0 x ∂μ) + (∫ x, Y s x 0 ∂μ) + (1 - ∫ x, Y s x m ∂μ)
    have e := integral_mono ai.1 (t.add v) (fun x => (sample_bounds ν ap au x mesh.ordered).2)
    change _ ≤ ∫ x, (U 0 x + Y s x 0) + (1 - Y s x m) ∂μ at e
    rwa [integral_add t v,integral_add (ui 0) zi,integral_sub (integrable_const _) mi,cm] at e
  have above : (∫ x, V 0 x ∂μ) ≤ (∫ x, B x ∂μ) + (d+δ) := by
    have e := integral_mono (vi 0) (bi.add (integrable_const (d+δ)))
      (fun x => (product_bounds ap au mesh pop ν x).1)
    change _ ≤ ∫ x, B x+(d+δ) ∂μ at e
    rwa [integral_add bi (integrable_const _),cm] at e
  have below : (∫ x, B x ∂μ) - (d+δ) - F P n s 0 ≤ (∫ x, V 1 x ∂μ) := by
    have t : Integrable (fun x => B x - (d+δ)) μ := bi.sub (integrable_const _)
    have e := integral_mono (t.sub (integrable_const (F P n s 0))) (vi 1)
      (fun x => (product_bounds ap au mesh pop ν x).2)
    change (∫ x, B x - (d+δ) - F P n s 0 ∂μ) ≤ _ at e
    rwa [integral_sub t (integrable_const _),integral_sub bi (integrable_const _),cm,cm] at e
  have c0 : (∫ x, U 0 x ∂μ) - (∫ x, V 0 x ∂μ) ≤ cost P ν n m a s :=
    (le_abs_self _).trans (le_max_left ..)
  have c1 : -cost P ν n m a s ≤ (∫ x, U 1 x ∂μ) - (∫ x, V 1 x ∂μ) :=
    (neg_le_neg (le_max_right ..)).trans (neg_abs_le _)
  have edge : F P n s 0 ≤ d+δ := by linarith [mesh.start,(abs_le.mp (pop 0 (Nat.zero_le m))).2]
  have top : 1-F P n s m ≤ d+δ := by linarith [mesh.last,(abs_le.mp (pop m le_rfl)).1]
  rw [← ai.2]
  change |(∫ x, A x ∂μ) - (∫ x, B x ∂μ)| ≤ _
  exact abs_le.mpr ⟨by linarith only [lower,below,c1,edge,mesh.pos,(abs_nonneg _).trans (pop m le_rfl)],
    by linarith only [upper,above,c0,edge,top]⟩

end SelfNormalized.WildCube.Endpoint
end

/-! ## General Criterion -/

/-!
# A finite deterministic criterion for the two-sided single wild bootstrap

The next results do not assert the moment and covariance estimates in
Checks. The criterion asks about deterministic thresholds and explicitly
records every quantity that has to be estimated.
-/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube
open Experiments Specification EmpiricalCube Grid Endpoint

def outerGrid (R : ℝ → ℝ) (m i : ℕ) : ℝ := R (((i:ℝ)+1)/((m:ℝ)+2))
def step (η : ℝ) (n : ℕ) : ℝ := η/(2*n)

section Geometry
variable {p : ℕ} [NeZero p] {P : RowLaw p} {A : Matrix (Fin p) (Fin p) ℝ}
def curve {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :=
  gaussianBoundary A (cube t) 0

omit [NeZero p] in
theorem curve_law (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    curve A t = (ProjectedSandwich.factorLaw A).real (cube t) :=
  (ProjectedSandwich.factorLaw_boundary _ _ (RowCoefficient.rectangleMeas (cube_rectangle t))).symm

omit [NeZero p] in
theorem curve_mono (A : Matrix (Fin p) (Fin p) ℝ) : Monotone (curve A) := by
  intro s t st
  rw [curve_law,curve_law]
  exact measureReal_mono (fun _ hx j => (hx j).trans st)

omit [NeZero p] in
theorem curve_range (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) : curve A t ∈ Icc (0:ℝ) 1 := by
  rw [curve_law]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem outer_mesh (std : standardRows P)
    (fac : ∀ i j, (∑ l, A i l * A j l) = correl P i j) (m : ℕ) :
    Mesh (curve A) (outerGrid (factorRadius A) m) m (1/((m:ℝ)+2)) := by
  let d := 1/((m:ℝ)+2)
  let s := outerGrid (factorRadius A) m
  have dp : 0 < d := by unfold d; positivity
  have id : ((m:ℝ)+2)*d = 1 := by unfold d; field_simp
  have eq (i : ℕ) (im : i ≤ m) : curve A (s i) = ((i:ℝ)+1)*d := by
    have le := mul_le_mul_of_nonneg_right (by exact_mod_cast im : (i:ℝ) ≤ m) dp.le
    have h0 : 0 ≤ (i:ℝ)*d := by positivity
    have a : ((i:ℝ)+1)*d ∈ Icc d (1-d) := ⟨by linarith, by linarith⟩
    have t : ((i:ℝ)+1)*d = ((i:ℝ)+1)/((m:ℝ)+2) := by unfold d; ring
    rw [t] at a ⊢
    exact reference_level P A std fac dp a
  have jump (i : ℕ) (im : i < m) : curve A (s (i+1)) = curve A (s i) + d := by
    rw [eq _ im,eq i im.le,Nat.cast_succ]
    ring
  change Mesh (curve A) s m d
  refine ⟨dp.le,curve_mono A,curve_range A,?_,?_,?_,?_⟩
  · rw [eq 0 (Nat.zero_le _)]
    simp
  · rw [eq m le_rfl]; linarith
  · intro i im
    exact le_of_not_ge (fun le => (not_le_of_gt (show curve A (s i) < curve A (s (i+1))
      by rw [jump i im]; linarith)) (curve_mono A le))
  · exact fun i im => (jump i im).le

end Geometry

/-- All four tests concern fixed radii. The last two use the two grids in
rank space, with n intervals on either side of a and n outer cells. -/
structure Checks {p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (P : RowLaw p)
    (n : ℕ) (R : ℝ → ℝ) (η a r : ℝ) : Prop where
  mean : |(∫ x, wildCDF ν (R a) x ∂sample P n) - a| ≤ r
  square : (∫ x, errSq ν (R a) a x ∂sample P n) ≤ r
  upper : Steps (sample P n) n (step η n) r (up ν R a (step η n))
  lower : Steps (sample P n) n (step η n) r (down ν R a (step η n))
  dep : cost P ν n n a (outerGrid R n) ≤ r

theorem step_info {η : ℝ} (ep : 0 < η) (n : ℕ) [NeZero n] :
    0 < step η n ∧ (n:ℝ)*step η n = η/2 ∧ 2*step η n = η/n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold step
  exact ⟨by positivity,by field_simp; ring,by field_simp; ring⟩

/-- Explicit finite-sample bound with the fourth-moment population term
from Section 2. The hypothesis checks the fitted law only at fixed radii. -/
theorem general_grid_criterion {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
    (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
    ∀ r : ℝ, 0 ≤ r → (∀ a ∈ Icc η (1-η), Checks ν P n (factorRadius A) η a r) →
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤
      3*(1/((n:ℝ)+2)+C*relaxed n p) + 2*r +
        128/η^2 * (4*r*(1+log n) + η/n + r) := by
  obtain ⟨C,S,cp,sp,pop⟩ := deterministic_cube h.moment h.lower
    (h.lower.trans_le h.ordered) h.freq_pos h.gap_lo h.gap_hi
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data fac r rp tests
  letI : IsProbabilityMeasure (sample P n) := Measure.pi.instIsProbabilityMeasure _
  have ep := h.eta_pos
  apply (uniform_iff ep h.eta_lt P).mpr
  intro a ha
  have chk := tests a ha
  let R := factorRadius A
  have lv : Levels (curve A) R η := fun _ ha' => reference_level P A data.std fac (half_pos ep) ha'
  have ref : Reference (curve A) η :=
    ⟨curve_mono A,curve_range A,fun u hu => ⟨R u,lv u hu⟩⟩
  obtain ⟨hp,eq,step2⟩ := step_info ep n
  have rank := signed_rank_grid ep h.eta_lt hp rp eq ha ref lv chk.upper chk.lower
  rw [step2] at rank
  have bound := rank.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl chk.square)
    (show 0 ≤ 128/η^2 by positivity))
  have dep := same_sample (ep.trans_le ha.1) (show a < 1 by linarith [ha.2])
    (outer_mesh data.std fac n) (fun i _ => pop n p P A data fac (outerGrid R n i)) ν
  have d := dep.trans (add_le_add le_rfl chk.dep)
  unfold signedError
  have em := chk.mean
  unfold R at bound
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp d).1,(abs_le.mp bound).1,(abs_le.mp em).2],
    by linarith only [(abs_le.mp d).2,(abs_le.mp bound).2,(abs_le.mp em).1]⟩

end SelfNormalized.WildCube
end

/-! ## Criterion Rate -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.WildCube
open Experiments Specification EmpiricalCube Grid

/-- One extra logarithm in n beyond the Section 2 remainder. -/
def gridRate (n p : ℕ) : ℝ := relaxed n p * (1+log n)

theorem gridRate_le {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    gridRate n p ≤ ((bandLog n p)^3 + (bandLog n p)^2 * (1+log n)^5) / n * (1+log n) := by
  have ln := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  exact mul_le_mul_of_nonneg_right (relaxed_le hn hp) (by linarith)

theorem relaxed_floor {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    1/(n:ℝ) ≤ relaxed n p := by
  have lp := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp)
  have ln := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have h : 1 ≤ ell p := by unfold ell; linarith
  exact div_le_div_of_nonneg_right ((one_le_pow₀ h).trans
    (le_add_of_nonneg_right (by positivity))) (Nat.cast_nonneg _)

/-- Sufficient empirical estimates at deterministic radii. This is a
hypothesis in the next implication and has no proof in this file. -/
def FixedRadiusEstimates (ν : ProbabilityMeasure ℝ) (η β M κ K b ρ : ℝ) : Prop :=
  ∃ L T : ℝ, 0 < L ∧ 0 < T ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    (p : ℝ) ≤ exp ((n : ℝ)^β) → ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
      Data T M κ K b ρ n P → (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ a ∈ Icc η (1-η), Checks ν P n (factorRadius A) η a (L*relaxed n p)

/-- Conditional implication for the full dimension range. This result does
not discharge FixedRadiusEstimates from Parameters. -/
theorem upper_of_fixed_radii {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
    (h : Parameters ν B η β M κ K b ρ)
    (est : FixedRadiusEstimates ν η β M κ K b ρ) :
    Upper gridRate ν η β M κ K b ρ := by
  obtain ⟨C,S,cp,sp,criterion⟩ := general_grid_criterion h
  obtain ⟨L,T,lp,_,checks⟩ := est
  have ep := h.eta_pos
  refine ⟨3*(1+C) + 2*L + 128/η^2*(5*L+1),max S T,by positivity,sp.trans_le (le_max_left ..),?_⟩
  intro n p _ _ dim P data
  obtain ⟨A,fac⟩ := Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  have r0 := relaxed_nonneg (NeZero.pos n) (NeZero.pos p)
  have values := checks n p dim P A (data.restrict (le_max_right ..)) fac
  apply (criterion n p P A (data.restrict (le_max_left ..)) fac (L*relaxed n p)
    (mul_nonneg lp.le r0) values).trans
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have l := log_nonneg (by exact_mod_cast NeZero.pos n : 1 ≤ (n:ℝ))
  have rg : relaxed n p ≤ gridRate n p := le_mul_of_one_le_right r0 (by linarith)
  have fl := (relaxed_floor (NeZero.pos n) (NeZero.pos p)).trans rg
  have d : 1/((n:ℝ)+2) ≤ gridRate n p :=
    (one_div_le_one_div_of_le np (by linarith : (n:ℝ) ≤ n+2)).trans fl
  have q : η/n ≤ gridRate n p :=
    (div_le_div_of_nonneg_right (by linarith [h.eta_lt] : η ≤ 1) np.le).trans fl
  have s : 4*(L*relaxed n p)*(1+log n) + η/n + L*relaxed n p ≤ (5*L+1)*gridRate n p := by
    have z : 4*(L*relaxed n p)*(1+log n) = 4*L*gridRate n p := by unfold gridRate; ring
    linarith only [z,q,mul_le_mul_of_nonneg_left rg lp.le]
  linarith only [mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 128/η^2),
    d,mul_le_mul_of_nonneg_left rg cp.le,mul_le_mul_of_nonneg_left rg lp.le]

namespace Gaussian
open PositiveScalar

/-- Finite-sample signed comparison for every central level. It is possible
to select all radii from the exact observed CDF independently of the weights. -/
theorem exact_grid_criterion {n p : ℕ} [NeZero p] (hn : 2 ≤ n)
    {η : ℝ} (ep : 0 < η) (eu : η < 1/2) :
    ∃ R : ℝ → ℝ, Levels (observedCDF n p) R η ∧
    ∀ (ν : ProbabilityMeasure ℝ) (r : ℝ), 0 ≤ r → ∀ a ∈ Icc η (1-η),
    GridTest ν n p n R a (step η n) r →
    |signedError ν n (gaussianRows p) a - (a - M ν n p (R a))| ≤
      128/η^2 * (4*r*(1+log n)+η/n + columnError ν n p (R a) a) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨R,lv⟩ := levels_exist (observed_reference (p:=p) hn ep)
  obtain ⟨hp,e,s⟩ := step_info ep n
  refine ⟨R,lv,?_⟩
  intro ν r rp a ha test
  have q := signed_grid hn ep eu hp rp e ha lv test
  rwa [s] at q

end Gaussian
end SelfNormalized.WildCube
end
