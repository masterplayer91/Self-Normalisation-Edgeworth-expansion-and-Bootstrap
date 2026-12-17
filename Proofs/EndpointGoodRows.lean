import EndpointDamping
import EndpointTransfer

/-! The smoothing block can be selected using labels of the original rows.
The labels never involve the s positions in the signed difference. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators

def rawSample {p : ℕ} (P : RowLaw p) (n : ℕ) :=
  Measure.pi fun _ : Fin n => (P : Measure (Vec p))

instance raw_prob {p : ℕ} (P : RowLaw p) (n : ℕ) : IsProbabilityMeasure (rawSample P n) := by
  letI : IsProbabilityMeasure (P : Measure (Vec p)) := P.2
  exact Measure.pi.instIsProbabilityMeasure _

def badCount {n p : ℕ} (L : ℝ) (i : ℕ) (x : Rows n p) : ℝ :=
  ∑ k : Fin n, if k.val < i then (discard L).indicator (fun _ => (1:ℝ)) (x k) else 0

def manyBad {n p : ℕ} (L : ℝ) (i : ℕ) : Set (Rows n p) :=
  {x | (n:ℝ)/8 ≤ badCount L i x}

theorem badCount_meas {n p : ℕ} (L : ℝ) (i : ℕ) :
    Measurable (badCount (n:=n) (p:=p) L i) := by
  apply Finset.measurable_sum; intro k _
  by_cases h : k.val < i
  · simp only [h, if_true]
    exact (measurable_const.indicator (discard_meas p L)).comp (measurable_pi_apply k)
  · simp only [h, if_false]; exact measurable_const

theorem manyBad_meas {n p : ℕ} (L : ℝ) (i : ℕ) :
    MeasurableSet (manyBad (n:=n) (p:=p) L i) :=
  measurableSet_le measurable_const (badCount_meas _ _)

theorem manyBad_bound {p n : ℕ} (P : RowLaw p) (L : ℝ)
    (mass : (P : Measure (Vec p)).real (discard L) ≤ 1/32) (i : ℕ) :
    (rawSample P n).real (manyBad L i) ≤ exp (-(1/16:ℝ)*n) := by
  let μ := (P : Measure (Vec p))
  let S := discard (p:=p) L
  have ms : MeasurableSet S := discard_meas _ _
  let w := S.indicator (fun _ => (1:ℝ))
  let g := fun (k : Fin n) (x : Vec p) => exp (if k.val < i then w x else 0)
  let f := fun x : Rows n p => exp (badCount L i x)
  have eq (x : Rows n p) : f x = ∏ k, g k (x k) := by simp only [f,badCount,Real.exp_sum,g,w,S]
  have e1 : exp 1 ≤ 3 := by
    have b := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (by norm_num : |(1:ℝ)| ≤ 1))).2
    linarith
  have row (k : Fin n) : (∫ x, g k x ∂μ) ≤ exp (1/16) := by
    by_cases h : k.val < i
    · have iden : g k = fun x => 1 + S.indicator (fun _ => exp 1 - 1) x := by
        funext x
        by_cases hx : x ∈ S <;> simp [g,h,w,Set.indicator,hx]
      rw [iden, integral_add (integrable_const _) ((integrable_const _).indicator ms),
        integral_indicator ms, setIntegral_const, smul_eq_mul, integral_const,
        measureReal_univ_eq_one, one_smul]
      have m : μ.real S ≤ 1/32 := mass
      nlinarith [Real.add_one_le_exp (1/16), show 0 ≤ μ.real S from measureReal_nonneg]
    · simp only [g,h,if_false,exp_zero,integral_const,measureReal_univ_eq_one,one_smul]
      exact one_le_exp (by norm_num)
  have fi : Integrable f (rawSample P n) := by
    have m : Measurable f := (badCount_meas _ _).exp
    apply (integrable_const (exp n)).mono' m.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    have b (k : Fin n) : (if k.val < i then w (x k) else 0) ≤ (1:ℝ) := by
      by_cases a : x k ∈ S <;> simp [w, Set.indicator, a]
      split <;> norm_num
    exact (sum_le_sum (s:=univ) (fun k _ => b k)).trans_eq (by simp)
  have mgf : (∫ x, f x ∂(rawSample P n)) ≤ exp ((n:ℝ)*(1/16)) := by
    let ms' : (k : Fin n) → MeasureSpace (Vec p) := fun _ => ⟨μ⟩
    simp_rw [eq]
    apply (@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => Vec p) g ms'
      (fun _ => inferInstanceAs (SigmaFinite μ))).trans_le
    change (∏ k, ∫ x, g k x ∂μ) ≤ _
    apply (prod_le_prod (fun k _ => integral_nonneg (μ:=μ) (fun _ => (exp_pos _).le))
      (fun k _ => row k)).trans_eq
    rw [prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
  let u := exp ((n:ℝ)/8)
  have sub : manyBad L i ⊆ {x : Rows n p | u ≤ f x} := fun _ h => exp_le_exp.mpr h
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => (exp_pos _).le)) fi u
  apply (measureReal_mono sub).trans
  apply le_of_mul_le_mul_left _ (show 0 < u from exp_pos _)
  apply (mark.trans mgf).trans_eq
  unfold u; rw [← exp_add]; congr 1; ring

/-- A deterministic dichotomy for selecting the smoothing block. For
small i at least n/4 Gaussian rows remain. Otherwise at most n/8 of the
first i observations lie outside the cube on the retained event. -/
theorem block_choice {p n s i : ℕ} (n2 : 2*s ≤ n) (hi : i+s ≤ n)
    {L : ℝ} {x : Rows n p} (ok : x ∉ manyBad L i) :
    (n:ℝ)/4 ≤ ((n-(i+s):ℕ):ℝ) ∨ (n:ℝ)/8 < (i:ℝ)-badCount L i x := by
  have e : badCount L i x < (n:ℝ)/8 := lt_of_not_ge ok
  have h : (2:ℝ)*s ≤ n := by exact_mod_cast n2
  rw [Nat.cast_sub hi, Nat.cast_add]
  by_cases u : (i:ℝ) ≤ (n:ℝ)/4
  · left; linarith
  · right; linarith

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.manyBad_bound
