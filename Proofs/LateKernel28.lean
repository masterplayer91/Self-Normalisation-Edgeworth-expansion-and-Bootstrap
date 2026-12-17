import LateAverage28
import MixSplitResidual
import MixR28Paired
import MixSmoothUniform
import MixBoundDefs
/-! Translation of the late row replacement to the auxiliary Gaussian convolution. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology Matrix ContDiff
variable {p n s k : ℕ} {C D q M b ρ L κ K : ℝ}

variable {m i g : ℕ}

def exact28 (P : RowLaw p) (L : ℝ) (m n : ℕ) (B : Set (Vec p)) (w u : State p) :=
  ∫ y, accept Shield.denom B (u + w + inject n (Smooth.block (boundedLaw P L) n y))
    ∂goodRows P L m

def regular28 (s n : ℕ) (f : Vec (p+p) → ℝ) (B : Set (Vec p)) (w u : State p) :=
  ∫ z, f z * accept Shield.denom B (cap s u + w + inject n z)

def shift28 (P : RowLaw p) (L : ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (n i m g : ℕ) (t : Rows n p × Vec p) :=
  offset P L i m t.1 + gaussianPart A n g t.2

def pairing28 (P : RowLaw p) (L : ℝ) (n i : ℕ) :=
  ((rawSample P n).restrict (manyBad L i)ᶜ).prod (stdLaw p)

instance pair_finite28 (P : RowLaw p) (L : ℝ) (n i : ℕ) :
    IsFiniteMeasure (pairing28 P L n i) := by unfold pairing28; infer_instance

variable (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) {B : Set (Vec p)}

theorem shift_meas28 (L : ℝ) (n i m g : ℕ) : Measurable (shift28 P L A n i m g) :=
  ((offset_meas P L i m n).comp measurable_fst).add ((part_meas A n g).comp measurable_snd)

theorem exact_meas28 [IsProbabilityMeasure (boundedLaw P L)] (m n : ℕ)
    (mb : MeasurableSet B) (u : State p) : Measurable (fun w => exact28 P L m n B w u) := by
  let J := fun z : State p × Rows m p =>
    accept Shield.denom B (u + z.1 + inject n (Smooth.block (boundedLaw P L) n z.2))
  have mj : Measurable J :=
    (accept_meas Shield.measurable mb).comp ((measurable_const.add measurable_fst).add
      ((inject_meas n).comp ((Smooth.block_m _ n m).comp measurable_snd)))
  exact (mj.stronglyMeasurable.integral_prod_right' (ν:=goodRows P L m)).measurable

theorem exact_bound28 [IsProbabilityMeasure (boundedLaw P L)] (m n : ℕ) (B : Set (Vec p))
    (w u : State p) : |exact28 P L m n B w u| ≤ 1 := by
  letI : IsProbabilityMeasure (goodRows P L m) := Measure.pi.instIsProbabilityMeasure _
  unfold exact28
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (C:=(1:ℝ)) ?_)
  · simp
  exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact accept_bound _ _ _

theorem regular_meas28 {Y : Type*} [MeasurableSpace Y] {W : Y → State p} (mw : Measurable W)
    (s n : ℕ) {f : Vec (p+p) → ℝ} (mf : Measurable f) (mb : MeasurableSet B) :
    Measurable (Function.uncurry fun y => regular28 s n f B (W y)) := by
  let J := fun z : (Y × State p) × Vec (p+p) =>
    f z.2 * accept Shield.denom B (cap s z.1.2 + W z.1.1 + inject n z.2)
  have mj : Measurable J :=
    (mf.comp measurable_snd).mul ((accept_meas Shield.measurable mb).comp
      ((((cap_meas s).comp (measurable_snd.comp measurable_fst)).add
        (mw.comp (measurable_fst.comp measurable_fst))).add ((inject_meas n).comp measurable_snd)))
  exact (mj.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

def Refresh28 (P : RowLaw p) (L : ℝ) (n i m : ℕ) : Prop :=
  MeasurePreserving (fun z : Rows n p × Rows m p => offset P L i m z.1 +
      inject n (Smooth.block (boundedLaw P L) n z.2))
      (((rawSample P n).restrict (manyBad L i)ᶜ).prod (goodRows P L m))
      (((rawSample P n).restrict (manyBad L i)ᶜ).map (samplePart i))

theorem residual_pair28 (mb : MeasurableSet B)
    (prob : (P : Measure (Vec p)).real (discard L) < 1)
    (refresh : Refresh28 P L n i m) (g : ℕ) :
    residual Shield.denom L P A B n i i g =
      fun u => ∫ t, exact28 P L m n B (shift28 P L A n i m g t) u ∂pairing28 P L n i := by
  letI : IsProbabilityMeasure (boundedLaw P L) := (keepWeight_facts P L prob).2.2.2.1
  funext u
  have mi := (exact_meas28 P m n mb (L:=L) u).comp (shift_meas28 P A L n i m g)
  have ii : Integrable (fun t => exact28 P L m n B (shift28 P L A n i m g t) u)
      (pairing28 P L n i) := by
    apply (integrable_const (1:ℝ)).mono' mi.aestronglyMeasurable
    exact ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact exact_bound28 _ _ _ _ _ _
  rw [residual_decompose Shield.measurable mb prob A g u refresh]
  exact (integral_prod _ ii).symm

theorem residual_approx28 (np : 0 < n) (cn : 0 ≤ C) (dn : 0 ≤ D) (mb : MeasurableSet B)
    (prob : (P : Measure (Vec p)).real (discard L) < 1)
    (refresh : Refresh28 P L n i m)
    (zi : Integrable (fun t => (1+‖(shift28 P L A n i m g t).1‖)^(6*s)) (pairing28 P L n i))
    (zm : (∫ t, (1+‖(shift28 P L A n i m g t).1‖)^(6*s) ∂pairing28 P L n i) ≤ M)
    {f : Vec (p+p) → ℝ} (mf : Measurable f)
    (reg : ∀ w : State p, Reg (3*s) (D*(1+‖w.1‖)^(3*s)) (regular28 s n f B w))
    (ap : ∀ u w : State p, ‖u‖ ≤ (s:ℝ) → ‖w.1‖ ≤ (n:ℝ) →
      |exact28 P L m n B w u - ∫ z, f z * accept Shield.denom B (u + w + inject n z)| ≤
        C * stepSize n^(3*s)) :
    CompactApprox n s ((1+C+D)*M) (residual Shield.denom L P A B n i i g) := by
  letI : IsProbabilityMeasure (boundedLaw P L) := (keepWeight_facts P L prob).2.2.2.1
  let W := shift28 P L A n i m g
  have mw : Measurable W := shift_meas28 P A L n i m g
  rw [residual_pair28 P A mb prob refresh]
  refine compact_average28 _ np cn dn (fun t => ‖(W t).1‖) (fun _ => norm_nonneg _) zi zm
    (fun t => exact28 P L m n B (W t)) (fun t => regular28 s n f B (W t))
    (fun u => (exact_meas28 P m n mb u).comp mw) (fun t u => exact_bound28 _ _ _ _ _ _)
    (regular_meas28 mw s n mf mb) (fun t => reg (W t)) ?_
  intro u hu t ht
  dsimp only [regular28]
  rw [cap_eq s u hu]
  exact ap u (W t) hu ht

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.residual_approx28
