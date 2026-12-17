import SelfNormalized.Section837Center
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
private theorem population_pair_integrable {p:ℕ} (P:ProbabilityMeasure (Vec p))
    {M κ K:ℝ} (data:dataClass P M κ K) (i j:Fin p) :
    Integrable (fun x=>x i*x j) (P:Measure (Vec p)) := by
  have sqI (l:Fin p) : Integrable (fun x:Vec p=>(x l)^2) (P:Measure (Vec p)) := by
    by_contra hn; have h:=(data.1 l).2.1; rw [integral_undef hn] at h; norm_num at h
  have cap := ((sqI i).add (sqI j)).div_const 2
  apply cap.mono' ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
  filter_upwards with x; rw [Real.norm_eq_abs,abs_mul]
  change |x i| * |x j| ≤ ((x i)^2+(x j)^2)/2
  nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]


theorem gram_expectation (law : dataClass P M κ K) (f : Table p →ₗ[ℝ] ℝ) :
    (∫ v, f (outer v) ∂(P : Measure (Fin p → ℝ))) = f (pop id P) := by
  let g := fun i j (v : Fin p → ℝ) => f (basisTable i j)*(v i*v j)
  have a (i j) : Integrable (g i j) (P : Measure (Fin p → ℝ)) :=
    (population_pair_integrable P law i j).const_mul _
  have b (i) : Integrable (fun v => ∑ j,g i j v) (P : Measure (Fin p → ℝ)) :=
    integrable_finset_sum _ fun j _ => a i j
  have e : pop id P = ∑ i,∑ j,(pop id P i j) • basisTable i j := by
    funext i j
    simp [Finset.sum_apply,Pi.smul_apply,basisTable,ite_and,mul_ite]
  conv_rhs => rw [e]
  simp_rw [gram_contract f]
  rw [integral_finset_sum _ fun i _ => b i,map_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ fun j _ => a i j,map_sum]
  apply sum_congr rfl
  intro j _
  unfold g
  rw [integral_const_mul,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem g_average (law : dataClass P M κ K) (x : Rows n p) (s : ℝ)
    (F : Matrix (Fin p) (Fin p) ℝ) :
    gCorrection P F x s =
      empirical (fun v => gramResponse n P F s (outer v)) x -
        (∫ v, gramResponse n P F s (outer v) ∂(P : Measure (Fin p → ℝ))) +
      (∑ i,rowFunction n P F s (centered x i))/(n:ℝ)/√(n:ℝ) := by
  rw [gCorrection,gramCorrection,gram_expectation law,empirical]
  congr 1
  simp only [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [cubic_contract,row_cubic n P F s _,row_cubic n P F s (centered x i)]
  simp only [Finset.sum_div]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have e : (n:ℝ) = (√(n:ℝ))^2 := (sq_sqrt (Nat.cast_nonneg _)).symm
  conv_rhs => arg 1;arg 2;rw [e]
  ring
#print axioms g_average
end OrdinaryWildThreeHalves.Calibration.Endpoints
