import SelfNormalized.Section837RowScore
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit (fitStd fitFactor fitDual)
open EvenFit.One (fullCDF gramResponse)
open EvenFit.One.Trilinear (cubicResponse centeredCDF)
open EvenFit.One.Refit
open WildOrthantGeometry (orthant)
variable {s β : ℝ}
open EvenFit (Table outer affinePartial affineLayer)
open EvenFit.One.Trilinear (Cubic cubicLayer tensor monomial)
open scoped BigOperators
open EvenFit.One (fullTerm)
open EvenFit.One.Trilinear (weightedLayer weightedBase weightedMoment base_rows)
open EvenFit (gramDiff pop)
open WildCountSupport.PopulationAssembly (standardArray)
private theorem pair_int {p:ℕ} (P:ProbabilityMeasure (Vec p))
    {M κ K:ℝ} (data:dataClass P M κ K) (i j:Fin p) :
    Integrable (fun x=>x i*x j) (P:Measure (Vec p)) := by
  have sqI (l:Fin p) : Integrable (fun x:Vec p=>(x l)^2) (P:Measure (Vec p)) := by
    by_contra hn; have h:=(data.1 l).2.1; rw [integral_undef hn] at h; norm_num at h
  have cap := ((sqI i).add (sqI j)).div_const 2
  apply cap.mono' ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
  filter_upwards with x; rw [Real.norm_eq_abs,abs_mul]
  change |x i| * |x j| ≤ ((x i)^2+(x j)^2)/2
  nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]




theorem dyad_integrable (law : dataClass P M κ K) (f : Table p →ₗ[ℝ] ℝ) :
    Integrable (fun v => f (outer v)) (P : Measure (Fin p → ℝ)) := by
  simp_rw [gram_contract]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (pair_int P law i j).const_mul _

theorem cubic_integrable (law : dataClass P M κ K)
    {g : (Fin p → ℝ) → ℝ} (h : Cubic g) :
    Integrable g (P : Measure (Fin p → ℝ)) := by
  have m (i j k : Fin p) : Integrable
      (fun v => v i*v j*v k) (P : Measure (Fin p → ℝ)) := by
    have sq : Integrable (fun v => v i^2) (P : Measure (Fin p → ℝ)) := by
      simpa only [pow_two] using pair_int P law i i
    refine (sq.add (((law.1 j).2.2.1).add (law.1 k).2.2.1)).mono'
      (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul (measurable_pi_apply k)).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs]
    simpa only [one_mul,one_pow] using product_cost (v i) (v j) (v k) 1
  rw [funext h]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun k _ => (m i j k).const_mul _

def popShift (n : ℕ) (P : ProbabilityMeasure (Fin p → ℝ)) (F : Matrix (Fin p) (Fin p) ℝ)
    (s β : ℝ) (v : Fin p → ℝ) :=
  rowFunction n P F s v +
    (β*linearResponse n P F s v)*gramResponse n P F s (outer v)

theorem popShift_cubic : Cubic (popShift n P F s β) := by
  unfold popShift
  apply Cubic.add (row_cubic n P F s)
  simp_rw [linear_expand,gram_contract]
  simp only [sum_mul,mul_sum]
  apply Cubic.sum
  intro i
  apply Cubic.sum
  intro j
  apply Cubic.sum
  intro k
  convert (monomial i j k).smul
    (linearArray n P F s β k*gramResponse n P F s (basisTable i j)) using 1
  funext v
  ring

def calibrationLevel (n : ℕ) (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (s β : ℝ) :=
  gaussianMaxCDF F s +
    (∫ v, popShift n P F s β v ∂(P : Measure (Fin p → ℝ))) / √(n:ℝ)

theorem scaled_lead (hl : 0 < l) (size : mass (linearArray n P F s β) ≤ √l)
    (v : Fin p → ℝ) :
    let W := fittedWeights n P F s β l hl size
    responseScale n P F s l*l * lead (√(l/(n:ℝ))) W.forms.quad W.forms.cube W.lin v =
    gramResponse n P F s (outer v) + popShift n P F s β v / √(n:ℝ) := by
  intro W
  rw [lead,popShift,response_quad n P F s l hl,response_cube n P F s l hl,
    fitted_linear hl size,Real.sqrt_div hl.le]
  have eq : W.forms = (responseWeights n P F s l).forms := rfl
  rw [eq]
  unfold W
  ring

#print axioms popShift_cubic
#print axioms scaled_lead
end OrdinaryWildThreeHalves.Calibration.Endpoints
