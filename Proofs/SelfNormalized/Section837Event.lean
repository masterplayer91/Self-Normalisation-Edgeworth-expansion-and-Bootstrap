import SelfNormalized.Section837Actual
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

def shifted (J : Finset (Fin p)) (t : ℝ) (z : Fin p → ℝ) :=
  fun i => t + z (ordered J i)

theorem refit_event (h : ResponseMatch w P F x y s l α β)
    (t : ℝ) (z : Fin p → ℝ) (J : Finset (Fin p)) :
    refitTrial P F (ordered J) y t s β ⁻¹' orthant (shifted J t z) =
    tangentSet y (impulse w l α x) t z J := by
  ext v
  change (∀ i, t + z (ordered J i) ≤ refitTrial P F (ordered J) y t s β v i) ↔
    (∀ j ∈ J,t+z j ≤ lines y v j - t/2*(squares y v j-1)+impulse w l α x v)
  rw [← ordered_iff J (fun j => t+z j ≤ lines y v j - t/2*(squares y v j-1)+impulse w l α x v)]
  apply forall_congr'
  intro i
  have e : resample y v = draw y v := rfl
  simp only [refitTrial,displacement_eq w h,EvenFit.fitTrial,coordinateEmpiricalSquare,
    e,lines,squares,← Finset.sum_div,one_mul]
  ring_nf

theorem actual_eq (h : ResponseMatch w P F x y s l α β)
    (t : ℝ) (z : Fin p → ℝ) (J : Finset (Fin p)) (ν : ProbabilityMeasure ℝ) :
    actual P F (ordered J) y t s β ν (shifted J t z) =
    (Base.sample ν n).real (tangentSet y (impulse w l α x) t z J) := by
  rw [actual,refit_event w h]
  rfl

theorem coefficient_eq (h : ResponseMatch w P F x y s l α β)
    (u : Fin k ↪ Fin p) (ν : ProbabilityMeasure ℝ) :
    coeff P F u y s β ν = moveCoeff w ν l α x y u := by
  funext i j
  unfold EvenFit.One.Refit.coeff moveCoeff fourth
  rw [mul_assoc, mul_add,←mul_assoc β,(h i).1,(h i).2]
  ring

theorem density_eq (h : ResponseMatch w P F x y s l α β)
    (t : ℝ) (J : Finset (Fin p)) (ν : ProbabilityMeasure ℝ) :
    density P F (ordered J) y t s β ν (fitDual P (ordered J) (fun j => F (ordered J j))) =
    polynomial w P F ν x y J l α t := by
  funext v
  unfold density
  rw [coefficient_eq w h]
  rfl

theorem norm_eq (h : ResponseMatch w P F x y s l α β)
    (t : ℝ) (J : Finset (Fin p)) (ν : ProbabilityMeasure ℝ) :
    sizeL2 P F (ordered J) y t s β ν (fun i => F (ordered J i)) =
    densityNorm w P F ν x y J l α t := by
  simp only [sizeL2,densityNorm,density_eq w h]

theorem approximation_eq (h : ResponseMatch w P F x y s l α β)
    (t : ℝ) (J : Finset (Fin p)) (ν : ProbabilityMeasure ℝ) (q : Fin J.card → ℝ) :
    approximation P F (ordered J) y t s β ν (fun i => F (ordered J i)) q =
    ∫ v in fitFactor (fun i => F (ordered J i)) ⁻¹' orthant q,
      polynomial w P F ν x y J l α t v ∂fitStd p := by
  simp only [approximation,density_eq w h]
#print axioms actual_eq
#print axioms approximation_eq
end OrdinaryWildThreeHalves.Calibration.Endpoints
