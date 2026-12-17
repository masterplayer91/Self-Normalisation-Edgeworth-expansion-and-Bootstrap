import HD44.Smooth
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

/- The finite Gaussian translation proof reuses the project's
Section838Winner. The projection matrix here is rectangular, and
the sign doubling below does not require full rank. -/
namespace Winner
open Set
abbrev V (k : ℕ) := Fin k → ℝ
def dot {k : ℕ} (x y : V k) := ∑ i,x i*y i
abbrev freq (k : ℕ) := stdPi (Fin k)
def spatial {k:ℕ} (x y:V k) : ℝ := ∏ j,gaussianPDFReal (x j) 1 (y j)
private theorem spatial_nonneg {k:ℕ} (x y:V k) : 0≤spatial x y :=
  Finset.prod_nonneg (fun _ _=>gaussianPDFReal_nonneg _ _ _)
private theorem integrable_spatial {k:ℕ} (x:V k) : Integrable (spatial x) := by
  exact Integrable.fintype_prod (fun i=>integrable_gaussianPDFReal (x i) 1)

private theorem spatial_formula {k:ℕ} (x y:V k) : spatial x y =
    (Real.sqrt (2*Real.pi))⁻¹^k*Real.exp (-dot (x-y) (x-y)/2) := by
  unfold spatial dot
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum,Pi.sub_apply]
  congr 2
  rw [←Finset.sum_neg_distrib,Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring

private theorem box_formula {k:ℕ} (x:V k) (A:Fin k→Set ℝ) (hA:∀j,MeasurableSet (A j)) :
    (∫ y in univ.pi A,spatial x y) = ∏ j, (gaussianReal (x j) 1).real (A j) := by
  rw [←integral_indicator (MeasurableSet.univ_pi hA)]
  have e (y:V k) : (univ.pi A).indicator (spatial x) y =
      ∏ j,(A j).indicator (gaussianPDFReal (x j) 1) (y j) := by
    classical
    by_cases hy:y∈univ.pi A
    · rw [indicator_of_mem hy];unfold spatial;apply Finset.prod_congr rfl;intro j _
      rw [indicator_of_mem (hy j (mem_univ _))]
    · rw [indicator_of_not_mem hy]
      have bad:∃ j, y j∉A j := by simpa [Set.mem_univ_pi] using hy
      obtain ⟨i,hi⟩:=bad
      symm;exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl;intro j hj
  rw [integral_indicator (hA j),measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num),
      ENNReal.toReal_ofReal (integral_nonneg (fun z=>gaussianPDFReal_nonneg _ _ _))]

/-- Exact Lebesgue density of the smoothing law for each observed vector. -/
private theorem actual_noise_density {k:ℕ} (x:V k) :
    (volume :Measure (V k)).withDensity (fun y=>ENNReal.ofReal (spatial x y)) =
      Measure.pi (fun j=>gaussianReal (x j) 1) := by
  symm;apply Measure.pi_eq
  intro A hA
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ←ofReal_integral_eq_lintegral_ofReal (integrable_spatial x).integrableOn
      (ae_of_all _ (spatial_nonneg x)),box_formula x A hA]
  simp only [measureReal_def]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
  apply Finset.prod_congr rfl;intro i _
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

def likelihood {k:ℕ} (h g:V k) := exp (dot h g-dot h h/2)

private theorem like_meas {k:ℕ} (h:V k) : Measurable (likelihood h) := by
  unfold likelihood dot; fun_prop

/-- Cameron--Martin change of measure for the actual finite Gaussian reference. -/
private theorem normal_translation_density {k:ℕ} (h:V k) :
    (freq k).withDensity (fun g=>ENNReal.ofReal (likelihood h g)) =
       Measure.pi (fun j=>gaussianReal (h j) 1) := by
  have q (y:V k) : -dot (h-y) (h-y)/2 =
      -dot ((0:V k)-y) (0-y)/2+(dot h y-dot h h/2) := by
    unfold dot;simp only [Pi.sub_apply,Pi.zero_apply,zero_sub]
    simp only [neg_div,Finset.sum_div,←Finset.sum_neg_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _;ring
  have ratio (y:V k) : spatial h y=spatial 0 y*likelihood h y := by
    simp only [spatial_formula,likelihood,q y,exp_add,mul_assoc]
  have m:Measurable (fun y:V k=>ENNReal.ofReal (spatial 0 y)) := by
    unfold spatial;apply Measurable.ennreal_ofReal;apply Finset.measurable_prod
    intro i _;exact (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have base : freq k=volume.withDensity (fun y=>ENNReal.ofReal (spatial (0:V k) y)) :=
    (actual_noise_density 0).symm
  rw [base,←withDensity_mul _ m (like_meas h).ennreal_ofReal,←actual_noise_density h]
  congr 1;funext x;simp only [Pi.mul_apply,ratio]
  symm;exact ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _=>gaussianPDFReal_nonneg _ _ _))

/-- The Gaussian mass of an arbitrary measurable event after translating
the input coordinates is an integral over the original coordinates. -/
theorem translated_mass {k:ℕ} (h:V k) (S:Set (V k)) (hm:MeasurableSet S) :
    (freq k).real {g | h+g∈S} = ∫ g in S,likelihood h g ∂freq k := by
  have mp:MeasurePreserving (fun g:V k=>h+g) (freq k) (Measure.pi fun i=>gaussianReal (h i) 1) :=
    measurePreserving_pi _ _ (fun i=> (show MeasurePreserving (fun y:ℝ=>h i+y) (gaussianReal 0 1)
      (gaussianReal (h i) 1) from ⟨measurable_const.add measurable_id,by simpa using
        (gaussianReal_map_const_add (μ:=0) (v:=1) (h i))⟩))
  change (freq k).real ((fun g=>h+g) ⁻¹' S)=_
  rw [mp.measureReal_preimage hm.nullMeasurableSet,←normal_translation_density,
    measureReal_def,withDensity_apply _ hm]
  symm;exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun g=>show 0≤likelihood h g from exp_nonneg _)
    (like_meas h).aestronglyMeasurable



end Winner
end HD44.Six
