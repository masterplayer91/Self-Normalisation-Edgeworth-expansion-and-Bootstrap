import Wild45.Lower
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/-- Scalar sample with a signed deterministic shift at one specified index. -/
def spike (A : ℝ) (i : Fin n) (z : Fin n → ℝ) : Rows n 1 :=
  fun j _ => z j + if j = i then A else 0

theorem spike_meas (A : ℝ) (i : Fin n) : Measurable (spike A i) := by
  unfold spike
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro k
  exact (measurable_pi_apply j).add measurable_const

def signedMass (A : ℝ) (E : Set (Rows n 1)) (i : Fin n) :=
  (gaussianColumn n).real (spike A i ⁻¹' E)

theorem coin_marginal (i : Fin n) :
    (Measure.pi (fun _ : Fin n => coin)).map (fun b => b i) = coin := by
  ext1 S hS
  let T := fun j : Fin n => if j = i then S else Set.univ
  have eq : (fun b : Fin n → Bool => b i) ⁻¹' S = Set.univ.pi T := by
    ext b
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j = i <;> simp [T,hj,h]
    · intro h
      simpa [T] using h i
  rw [Measure.map_apply (measurable_pi_apply i) hS,eq,Measure.pi_pi]
  have each (j : Fin n) : coin (T j) = if j = i then coin S else 1 := by
    by_cases h : j = i <;> simp only [T,h,↓reduceIte,measure_univ]
  simp_rw [each]
  simp

theorem fixed_signs (A : ℝ) {E : Set (Rows n 1)} (me : MeasurableSet E) (i : Fin n) :
    massAt A E {i} = (signedMass A E i + signedMass (-A) E i)/2 := by
  let B := Measure.pi (fun _ : Fin n => coin)
  let D := gaussianColumn n
  let f : (Fin n → ℝ) × (Fin n → Bool) → Rows n 1 :=
    fun z => spike (if z.2 i then A else -A) i z.1
  have pr := (measurePreserving_arrowProdEquivProdArrow ℝ Bool (Fin n)
    (fun _ => N01) (fun _ => coin)).symm
  have eq : f = takeRows Y (Z A) {i} ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool (Fin n)).symm := by
    ext z j k
    change spike (if z.2 i then A else -A) i z.1 j k =
      takeRows Y (Z A) {i} (fun j => (z.1 j,z.2 j)) j k
    by_cases h : j = i <;> simp [takeRows,spike,Y,Z,h]
  have mt : Measurable (takeRows Y (Z A) {i}) := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j = i
    · simpa [takeRows,h] using (zm A).comp (show Measurable (fun z : Fin n → Ω => z i) from measurable_pi_apply i)
    · simpa [takeRows,h] using ym.comp (show Measurable (fun z : Fin n → Ω => z j) from measurable_pi_apply j)
  have mf : Measurable f := by rw [eq]; exact mt.comp pr.measurable
  have idf : massAt A E {i} = (D.prod B).real (f ⁻¹' E) := by
    rw [eq, Set.preimage_comp,pr.measureReal_preimage (mt me).nullMeasurableSet]
    rfl
  let m : Bool → ℝ≥0∞ := fun s => D (spike (if s then A else -A) i ⁻¹' E)
  rw [idf,measureReal_def, Measure.prod_apply_symm (mf me)]
  change (∫⁻ b, m (b i) ∂B).toReal = _
  have mc : Measurable m := measurable_of_countable _
  rw [←lintegral_map mc (measurable_pi_apply i)]
  unfold B
  rw [coin_marginal, lintegral_fintype, Fintype.sum_bool]
  have even (s : Bool) : coin {s} = ENNReal.ofReal (1/2 : ℝ) := by
    cases s <;> norm_num [coin, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply,
      ENNReal.ofReal_div_of_pos]
  have fin (s : Bool) : m s ≠ ∞ := measure_ne_top _ _
  rw [even,even,ENNReal.toReal_add (ENNReal.mul_ne_top (fin _) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (fin _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)]
  change signedMass A E i * (1/2) + signedMass (-A) E i * (1/2) = _
  ring

def signedCoverage (R : Rule) (η a u : ℝ) (n : ℕ) :=
  (∑ i, signedMass (amplitude u n) (event R η a n) i) / (n : ℝ)

theorem sign_average (R : Rule) (ep : 0 < η) (eu : η < 1/2) (ha : a ∈ Set.Icc η (1-η))
    (x : ℝ) (n : ℕ) : oneCoverage R η a x n =
    (signedCoverage R η a x n + signedCoverage R η a (-x) n)/2 := by
  unfold oneCoverage one signedCoverage
  simp_rw [fixed_signs _ (event_meas R ep eu ha n),amplitude,neg_mul]
  rw [← sum_div,sum_add_distrib]
  ring

end Wild45
#print axioms Wild45.sign_average
