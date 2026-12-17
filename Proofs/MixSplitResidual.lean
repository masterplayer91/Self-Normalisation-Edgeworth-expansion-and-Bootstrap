import MixSplitLaw
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

theorem residual_decompose {P : RowLaw p} {L : ℝ} {d : ℝ → ℝ} {B : Set (Vec p)}
    {n i m : ℕ} (md : Measurable d) (mb : MeasurableSet B)
    (prob : (P : Measure (Vec p)).real (discard L) < 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (g : ℕ) (u : State p)
    (law : MeasurePreserving (fun z : Rows n p × Rows m p => offset P L i m z.1 +
      inject n (Smooth.block (boundedLaw P L) n z.2))
      (((rawSample P n).restrict (manyBad L i)ᶜ).prod (goodRows P L m))
      (((rawSample P n).restrict (manyBad L i)ᶜ).map (samplePart i))) :
    residual d L P A B n i i g u =
      ∫ x : Rows n p in (manyBad L i)ᶜ, ∫ z, ∫ y,
        accept d B (u + (offset P L i m x + gaussianPart A n g z) +
          inject n (Smooth.block (boundedLaw P L) n y))
        ∂goodRows P L m ∂stdLaw p ∂rawSample P n := by
  letI : IsProbabilityMeasure (boundedLaw P L) := (keepWeight_facts P L prob).2.2.2.1
  letI : IsProbabilityMeasure (goodRows P L m) := Measure.pi.instIsProbabilityMeasure _
  let μ := (rawSample P n).restrict (manyBad L i)ᶜ
  let ν := goodRows P L m
  let H := fun v : State p => ∫ z, accept d B (u + v + gaussianPart A n g z) ∂stdLaw p
  have mh : Measurable H := by
    have t : Measurable (fun z : State p × Vec p =>
        accept d B (u + z.1 + gaussianPart A n g z.2)) :=
      (accept_meas md mb).comp ((measurable_const.add measurable_fst).add
         ((part_meas A n g).comp measurable_snd))
    exact (t.stronglyMeasurable.integral_prod_right' (ν:=stdLaw p)).measurable
  have hb (v : State p) : |H v| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    apply le_trans (b:=∫ _ : Vec p, (1:ℝ) ∂stdLaw p)
    · exact integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const _)
        (ae_of_all _ fun _ => accept_bound _ _ _)
    simp
  let K := fun t : Rows n p × Rows m p => H (join P L i n m t)
  have ki : Integrable K (μ.prod ν) := by
    apply (integrable_const (1:ℝ)).mono' (mh.comp (join_meas P L i n m)).aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs]; exact hb _
  have eq : residual d L P A B n i i g u = ∫ t, K t ∂μ.prod ν := by
    have e := integral_map (μ:=μ.prod ν) law.measurable.aemeasurable mh.aestronglyMeasurable
    change MeasurePreserving _ (μ.prod ν) _ at law
    rw [law.map_eq,integral_map (sample_meas n i).aemeasurable mh.aestronglyMeasurable] at e
    exact e
  rw [eq,integral_prod _ ki]
  apply integral_congr_ae; apply ae_of_all; intro x
  let f := fun (y : Rows m p) (z : Vec p) => accept d B
    (u + (offset P L i m x + gaussianPart A n g z) + inject n (Smooth.block (boundedLaw P L) n y))
  have fi : Integrable (Function.uncurry f) (ν.prod (stdLaw p)) := by
    have fm : Measurable (Function.uncurry f) := (accept_meas md mb).comp
      ((measurable_const.add (measurable_const.add ((part_meas A n g).comp measurable_snd))).add
        ((inject_meas n).comp ((Smooth.block_m _ _ _).comp measurable_fst)))
    apply (integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs]; exact accept_bound _ _ _
  refine Eq.trans ?_ (integral_integral_swap fi)
  apply integral_congr_ae; apply ae_of_all; intro y
  apply integral_congr_ae; apply ae_of_all; intro z
  dsimp only [f,join]
  congr 1
  abel

/-- If fewer than n/4 Gaussian rows are left, the retained stage factors
through a bounded component of sample size m = ⌈n/8⌉. -/
theorem bounded_choice {n i s : ℕ} {L : ℝ} (n2 : 2*s ≤ n) (hi : i+s ≤ n)
    (small : ((n-(i+s):ℕ):ℝ) < (n:ℝ)/4) (x : Rows n p) (ok : x ∉ manyBad L i) :
    ⌈(n:ℝ)/8⌉₊ ≤ (active i (labels L x)).card := by
  apply Nat.ceil_le.mpr
  rw [active_count _ x (show i ≤ n by omega)]
  exact ((block_choice n2 hi ok).resolve_left (not_le.mpr small)).le

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.residual_decompose
