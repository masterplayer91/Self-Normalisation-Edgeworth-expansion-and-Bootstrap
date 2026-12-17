import PrepivotOccupancy
import Mathlib.Data.Complex.ExponentialBounds

/-! Control the total number of marked rows by the exponential moment of
the number of marked cells. This avoids assuming a regular array of marks. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint RareColumns
variable {n p : ℕ}
def width (n : ℕ) := Real.sqrt (Real.log n)
theorem width_growth : Tendsto width atTop atTop := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold width
  simpa only [Real.sqrt_eq_rpow] using
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hg

def markCost (c : Cell) : ℝ := if c=0 then 0 else 1
def mass (m : Marks n p) := ∑ j, ∑ i, markCost (m j i)

theorem row_le_mass (z : Latent n p) : ((marked z).card:ℝ) ≤ mass z.1 := by
  unfold mass
  rw [Finset.sum_comm]
  have nn (i : Fin n) (j : Fin p) : 0 ≤ markCost (z.1 j i) := by
    unfold markCost; split <;> norm_num
  calc
    _ = ∑ _i ∈ marked z, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ marked z, ∑ j, markCost (z.1 j i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
      have h := Finset.single_le_sum (f:=fun j => markCost (z.1 j i))
        (fun j _ => nn i j) (Finset.mem_univ j)
      exact (show (1:ℝ) ≤ markCost (z.1 j i) by simp [markCost,hj]).trans h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => Finset.sum_nonneg (fun j _ => nn i j))

theorem cost_mgf {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    (∫ c, Real.exp (markCost c) ∂markLaw q) = 1+(Real.exp 1-1)*q := by
  let f (c : Cell) := Real.exp (markCost c)
  have hi (a : ℝ) (j : Cell) : Integrable f (ENNReal.ofReal a • Measure.dirac j) :=
    (Integrable.of_finite (μ := Measure.dirac j)).smul_measure ENNReal.ofReal_ne_top
  change (∫ c, f c ∂markLaw q) = _
  rw [markLaw,integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp [integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr hQ),
    ENNReal.toReal_ofReal (show 0≤q/2 by positivity),smul_eq_mul,f,markCost,
    show (2:Cell) ≠ 0 by decide]
  ring

theorem array_mgf {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    (∫ m, Real.exp (mass m) ∂array q n p) ≤
      Real.exp ((p:ℝ)*n*q*(Real.exp 1-1)) := by
  letI := markLaw_probability hq hQ
  letI cellSpace : MeasureSpace Cell := {volume := markLaw q}
  letI cellPr : IsProbabilityMeasure (volume : Measure Cell) := markLaw_probability hq hQ
  letI colPr : IsProbabilityMeasure (col q n) := ⟨by
    simp only [col,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  letI cc : IsProbabilityMeasure (volume : Measure (Fin n → Cell)) := colPr
  have colmgf : (∫ m, Real.exp (∑ i, markCost (m i)) ∂col q n) =
      (1+(Real.exp 1-1)*q)^n := by
    simp_rw [Real.exp_sum]
    have h : (∫ x, ∏ i : Fin n, Real.exp (markCost (x i)) ∂col q n) =
        ∏ _i : Fin n, (∫ c, Real.exp (markCost c) ∂markLaw q) :=
      integral_fintype_prod_eq_prod (Fin n) (E:=fun _ => Cell) (fun _ c => Real.exp (markCost c))
    rw [h]
    simp [cost_mgf hq hQ]
  have hm : (∫ m, Real.exp (mass m) ∂array q n p) =
      ((1+(Real.exp 1-1)*q)^n)^p := by
    simp only [mass,Real.exp_sum (s:=Finset.univ (α:=Fin p))]
    have h : (∫ m, ∏ j : Fin p, Real.exp (∑ i : Fin n, markCost (m j i)) ∂array q n p) =
        ∏ _j : Fin p, (∫ m, Real.exp (∑ i : Fin n, markCost (m i)) ∂col q n) :=
      integral_fintype_prod_eq_prod (Fin p) (E:=fun _ => Fin n → Cell)
        (fun _ m => Real.exp (∑ i : Fin n, markCost (m i)))
    rw [h]
    simp [colmgf]
  rw [hm,show (p:ℝ)*n*q*(Real.exp 1-1) = p*(n*((Real.exp 1-1)*q)) by ring,
    Real.exp_nat_mul,Real.exp_nat_mul]
  have H : 0 ≤ (Real.exp 1-1)*q :=
    mul_nonneg (by linarith [Real.add_one_le_exp 1]) hq
  exact pow_le_pow_left₀ (pow_nonneg (by linarith) _)
    (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ((Real.exp 1-1)*q)]) _) _

theorem mass_scale (hn : 2 ≤ (n:ℝ)) (hl : 1 ≤ Real.log n) :
    (size n:ℝ)*n*cellRate n ≤ width n + 1/2 := by
  obtain ⟨h₀,_,hnq⟩ := rate_constraints hn hl
  have hp : 0 < (n:ℝ) := by linarith
  have lp : 0 < Real.log n := by linarith
  have sp := Real.sqrt_pos_of_pos lp
  have hs : size n = RareColumns.dim n :=
    max_eq_right (Nat.ceil_pos.mpr (mul_pos hp (pow_pos lp _)))
  have hc : (size n:ℝ) ≤ n*(Real.log n)^3 + 1 := by
    rw [hs]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)*(Real.log n)^3)).le
  calc
    _ ≤ (n*(Real.log n)^3 + 1)*n*cellRate n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le) h₀
    _ = width n + n*cellRate n := by
      rw [add_mul,add_mul,one_mul]
      congr 1
      unfold width cellRate
      field_simp
      linear_combination - (n:ℝ)^2 * (Real.log n)^2 * Real.sq_sqrt lp.le
    _ ≤ _ := add_le_add le_rfl hnq

theorem mass_vanish : Tendsto (fun n => original n
    {z | 2 * width n < ((marked z).card:ℝ)}) atTop (𝓝 0) := by
  have bd : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(1/10 * width n))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (width_growth.const_mul_atTop (show (0:ℝ)<1/10 by norm_num)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ≥0∞))
    tendsto_const_nhds bd (Eventually.of_forall (fun _ => zero_le _))
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,hg.eventually_ge_atTop 1,width_growth.eventually_ge_atTop 10]
    with n hn hl hw
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h₀,h₁,-⟩ := rate_constraints hnR hl
  letI := markLaw_probability h₀ h₁
  letI : IsProbabilityMeasure (gauss n (size n)) := ⟨by
    simp only [gauss,Occupancy.gaussianColumn,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  let μ := array (cellRate n) n (size n)
  letI mpr : IsProbabilityMeasure μ := ⟨by
    simp only [μ,array,col,Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  let A := {m : Marks n (size n) | Real.exp (2 * width n) ≤ Real.exp (mass m)}
  have sub : {z : recordSpace n | 2*width n < ((marked z).card:ℝ)} ⊆
      A ×ˢ (Set.univ : Set (NormalData n (size n))) := by
    intro z hz
    exact ⟨Real.exp_le_exp.mpr (le_trans (le_of_lt hz) (row_le_mass z)),mem_univ _⟩
  refine (measure_mono sub).trans ?_
  simp only [original,sampleLaw,Measure.prod_prod,measure_univ,mul_one]
  change μ A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  apply ENNReal.ofReal_le_ofReal
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun m => (Real.exp_pos (mass m)).le)) Integrable.of_finite
    (Real.exp (2*width n))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2*width n))
  refine (hm.trans (array_mgf h₀ h₁)).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  have HH := mul_le_mul_of_nonneg_right (mass_scale hnR hl)
    (show 0 ≤ Real.exp 1 - 1 by linarith [Real.add_one_le_exp 1])
  exact HH.trans (by nlinarith [Real.exp_one_lt_d9])
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.mass_vanish
