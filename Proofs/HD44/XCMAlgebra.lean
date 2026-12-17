import HD44.XCMCoord
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}

open Uniform.Cubic (On extendI selectSigns signDir)
open TrialPoly (entryD basisVec covar)
open Tiles (c4 c33 c22)
open MarkLF (Bdd)
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {s θ : Vec p} {v : I → ℝ}

def bil (g : ι → ℂ) (h r : ι → ι → ℂ) :=
  ∑ i,∑ j,(g i*g j/2 + h i j) * r i j

theorem bil_diag (g : ι → ℂ) (h : ι → ι → ℂ) (y : ι → ℂ) :
    bil g h (fun i j => y i*y j) = (contract1 g y)^2/2 + contract2 h y y := by
  simp only [bil,contract1,contract2,pow_two,sum_mul,mul_sum,Finset.sum_div,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

theorem lin_distrib (g f m σ : ι → ℂ) (n A z : ℂ) :
    (∑ i,g i*(n*(f i-A*σ i) + n^2*z*m i)) =
    n*(contract1 g f - A*contract1 g σ) + n^2*z*contract1 g m := by
  simp only [contract1,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  ring

theorem bil_distrib (g m σ : ι → ℂ) (h r : ι → ι → ℂ) (n : ℂ) :
    let Q := fun i j => n/2*(r i j - σ i*σ j) + n^2/2 * (m i*m j)
    (∀ i j,r i j = r j i) →
    (∑ i,∑ j, g i*g j*Q i j) + (∑ i,∑ j,h i j*(Q i j + Q j i)) =
      n*(bil g h r - bil g h (fun i j => σ i*σ j)) + n^2*bil g h (fun i j => m i*m j) := by
  intro Q symm
  simp only [bil,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  unfold Q
  rw [symm j i]
  ring

theorem model_distrib (g m f σ : ι → ℂ) (h r : ι → ι → ℂ) (n A z e : ℂ)
    (symm : ∀ i j,r i j = r j i) :
    contraction (1+n*(e-A^2/2)+(n*z)^2/2) (fun i => n*(f i-A*σ i) + n^2*z*m i)
      (fun i j => n/2*(r i j - σ i*σ j) + n^2/2*(m i*m j)) g h =
      1 + (n*(e + contract1 g f + bil g h r) +
        n^2/2*((z+contract1 g m)^2 + 2*contract2 h m m) -
          n*((A+contract1 g σ)^2/2 + contract2 h σ σ)) := by
  rw [contraction,add_assoc (_ + _ + _ + _),lin_distrib,bil_distrib _ _ _ _ _ _ symm,
    bil_diag,bil_diag]
  ring

end HD44.Six.Counts.SparseRank.Pop
