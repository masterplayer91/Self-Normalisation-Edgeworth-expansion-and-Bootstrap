/- Half widths and explicit mean prices for the Edgeworth part of linH0. -/
import SelfNormalized.Section816MeansEdge

open MeasureTheory Real Finset
open WildCountSupport.Specification (correl)

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K M₆ A B U Tm : ℝ}

def triNumer (M M₆ D Tm : ℝ) : ℝ :=
  sqrt (D * M₆) + 9 * sqrt D + 9 * Tm * (sqrt (D * M) + sqrt D)

theorem AvgW.triW_halfPrice (j r v : Fin p) (N : ℕ) (M M₆ D Tm : ℝ) :
    (triW j r v Tm N).halfPrice M M₆ D = triNumer M M₆ D Tm / sqrt N := by
  unfold triW triNumer
  simp only [halfPrice_add, halfPrice_smul, halfPrice_s3, halfPrice_sq, halfPrice_s1]
  ring

theorem AvgW.decW_halfPrice (T : Finset (Fin p)) (W : Finset (Fin p) → AvgW p) (d : ℕ)
    (M M₆ D : ℝ) :
    (decW T W d).halfPrice M M₆ D = Section811.decErr T (fun J => (W J).halfPrice M M₆ D) d := by
  unfold decW Section811.decErr
  rw [halfPrice_fsum]
  refine sum_congr rfl fun i _ => ?_
  rw [halfPrice_fsum]
  refine sum_congr rfl fun J _ => ?_
  split_ifs
  · rfl
  · exact halfPrice_zero _ _ _

def cubMass3 (ν : ProbabilityMeasure ℝ) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (T : Finset (Fin p)) (d : ℕ) : ℝ :=
  Section811.decErr T (fun J => ∑ ι, |Section811.edgeκ ν 3| * |D3 J ι|) d

theorem kappaEW_halfPrice (N : ℕ) (ν : ProbabilityMeasure ℝ) (Tm : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (d : ℕ)
    (M M₆ D : ℝ) :
    (kappaEW ν Tm N D3 T d).halfPrice M M₆ D =
      cubMass3 ν D3 T d * (triNumer M M₆ D Tm / sqrt N) := by
  unfold kappaEW cubMass3
  rw [AvgW.decW_halfPrice, ← decErr_weight_right]
  congr 1
  funext J
  rw [AvgW.halfPrice_fsum, Finset.sum_mul]
  exact sum_congr rfl fun i _ => by rw [AvgW.halfPrice_smul, AvgW.triW_halfPrice]

def refFactor (ν : ProbabilityMeasure ℝ) (s : ℝ) : ℝ :=
  2 * (∫ y, y ^ 4 ∂(ν : Measure ℝ)) + 2 * (|s * Section811.m3c ν| / 2 +
    |Section811.σc ν * s| / 2) ^ 2 * (∫ y, y ^ 6 ∂(ν : Measure ℝ))

theorem refFactor_nonneg (ν : ProbabilityMeasure ℝ) (s : ℝ) : 0 ≤ refFactor ν s :=
  add_nonneg (mul_nonneg two_pos.le (integral_nonneg fun _ => by positivity))
    (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))

def kappaHalf (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ) (s Tm : ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (d : ℕ)
    (a : Rows k p) : ℝ :=
  (kappaEW ν Tm N D3 T d).half (N := N) (popTriple P) (correl P) a +
    refFactor ν s * refHalf N ν s D3 T d a

theorem kappaHalf_nonneg (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (s : ℝ) (ht : 0 ≤ Tm) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (T : Finset (Fin p)) (d : ℕ) (a : Rows k p) : 0 ≤ kappaHalf N P ν s Tm D3 T d a :=
  add_nonneg (AvgW.half_nonneg (kappaEW_nonneg ν ht N D3 T d) _ _ _)
    (mul_nonneg (refFactor_nonneg _ _) (refHalf_nonneg _ _ _ _ _ _ _))

theorem kappaHalf_measurable (N : ℕ) (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (s Tm : ℝ) (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ)
    (T : Finset (Fin p)) (d : ℕ) :
    Measurable (kappaHalf (k := k) N P ν s Tm D3 T d) :=
  (AvgW.half_measurable _ _ _).add (measurable_const.mul (refHalf_measurable _ _ _ _ _ _))

def kappaNumer (M M₆ A U s Tm : ℝ) (ν : ProbabilityMeasure ℝ)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (d : ℕ) : ℝ :=
  cubMass3 ν D3 T d * triNumer M M₆ U Tm +
    refFactor ν s * (Section811.decErr T (fun J => refCoeff ν s D3 J * J.card) d * (32 * A * (M + 1)))

theorem triNumer_scale (N : ℕ) (M M₆ U Tm : ℝ) :
    triNumer M M₆ (U / N) Tm / sqrt N = triNumer M M₆ U Tm / N := by
  have hp : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  unfold triNumer
  rw [div_mul_eq_mul_div U _ M₆, div_mul_eq_mul_div U _ M, Real.sqrt_div' _ hp,
    Real.sqrt_div' _ hp, Real.sqrt_div' _ hp]
  conv_rhs =>
    arg 2
    rw [← Real.sq_sqrt hp]
  ring

theorem kappaHalf_rate (data : Section811.dataClass6 P M κ K M₆)
    (law : HalfLaw P Q A B) (hk : k ≤ N) (hD : halfCost N A B = U / N)
    (ν : ProbabilityMeasure ℝ) (s : ℝ) (ht : 0 ≤ Tm)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (d : ℕ) :
    MeanLe (sample Q k) (kappaHalf N P ν s Tm D3 T d)
      (kappaNumer M M₆ A U s Tm ν D3 T d / N) := by
  have z := AvgW.half_mean data law hk (kappaEW_nonneg ν ht N D3 T d)
  rw [kappaEW_halfPrice, hD, triNumer_scale] at z
  refine (z.add ((refHalf_mean data.1 law hk ν s D3 T d).scale (refFactor_nonneg ν s))).enlarge ?_
  unfold kappaNumer
  exact le_of_eq (by ring)

theorem kappaE_halves {ν : ProbabilityMeasure ℝ} {B₀ : ℝ} (hw : DoubleWild.skewWeightClass ν B₀)
    (P : ProbabilityMeasure (Vec p)) (hn : 0 < k + l) (x : Rows (k + l) p)
    (hm : ∀ j, |(∑ i, x i j) / ((k + l : ℕ) : ℝ)| ≤ 1)
    (hq : ∀ j, |Section811.Q0 x j j / ((k + l : ℕ) : ℝ) - 1| ≤ 1 / 12)
    (s : ℝ) (ht : 0 ≤ Tm)
    (D3 : (J : Finset (Fin p)) → (Fin 3 → Fin J.card) → ℝ) (T : Finset (Fin p)) (d : ℕ)
    (htri : ∀ a b c : Fin p,
      |AvgW.T3 x a b c - popTriple P a b c / sqrt ((k + l : ℕ) : ℝ)| ≤
        (AvgW.triW a b c Tm (k + l)).eval (popTriple P) (correl P) x) :
    |(∑ i, ∫ y, Section811.refRow ν s x D3 T d i y ∂(ν : Measure ℝ)) -
        kappaEpop ν (popTriple P) (k + l) D3 T d| ≤
      halvesWidth (kappaHalf (k + l) P ν s Tm D3 T d) (kappaHalf (k + l) P ν s Tm D3 T d) x := by
  have hi (i) : Integrable (Section811.refRow ν s x D3 T d i) (ν : Measure ℝ) :=
    Section811.cont_integrable hw.1 (Section811.refRow_cont ν x s D3 T d i)
  have wi := Section811.weight_pow_integrable hw.1
  have z := kappaE_fluct ν s x D3 T d (correl P) (popTriple P) hw.2.1 hi (wi 3) (wi 4) (wi 6) htri
  have z₁ := AvgW.eval_le_halves hn (kappaEW_nonneg ν ht (k + l) D3 T d) (popTriple P) (correl P) x
  have z₂ := mul_le_mul_of_nonneg_left (refHalf_split hn x hm hq ν s D3 T d) (refFactor_nonneg ν s)
  refine z.trans ((add_le_add z₁ z₂).trans_eq ?_)
  unfold halvesWidth kappaHalf
  ring

end OrdinaryWildThreeHalves.Section813
