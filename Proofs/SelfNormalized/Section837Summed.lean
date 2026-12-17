import SelfNormalized.Section837Movement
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
theorem affine_rows {δ : Type*} [Fintype δ] (b : Finset (Fin p) → δ → ℝ)
    (a : δ → ℝ) (m : ℕ) :
    affinePartial (fun J => ∑ i,b J i*a i) m =
      ∑ i,affinePartial (fun J => b J i) m*a i := by
  simp only [affinePartial,affineLayer,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro J _
  apply sum_congr rfl
  intro i _
  ring

def linearResponse (n : ℕ) (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (v : Fin p → ℝ) :=
  affinePartial (fun J => linLayer P F s J v) (truncOrder (rate n p))

def tCorrection (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) (s β : ℝ)
    (ν : ProbabilityMeasure ℝ) :=
  ∑ i,linearResponse n P F s (centeredDesign id x i)*rowPay P F x s β ν i

theorem nominal_total :
    affinePartial (nominal P F x s β ν) (truncOrder (rate n p)) =
      fullCDF P F x s + tCorrection P F x s β ν := by
  let b := fun J i => linLayer P F s J (centeredDesign id x i)
  have e := affine_rows b (rowPay P F x s β ν) (truncOrder (rate n p))
  unfold tCorrection linearResponse
  rw [← e]
  simp only [fullCDF,affinePartial,affineLayer,nominal_split,sum_add_distrib,mul_add,b]

def signedCorrection (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) (s β : ℝ)
    (ν : ProbabilityMeasure ℝ) (J : Finset (Fin p)) :=
  nominal P F x s β ν J - upperIntersection F J s

theorem signed_zero :
    signedCorrection P F x s β ν ∅ = 0 := by
  simp [signedCorrection,nominal,zero_joint]

/-- The exact centering identity for the signed correction. -/
theorem nominal_center [NeZero n] [NeZero p]
    (small : logSize n p^3/n ≤ 1)
    (law : dataClass P M κ K) (kp : 0 < κ) (up : 0 < K)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j)
    (x : Rows n p) (s β : ℝ) (ν : ProbabilityMeasure ℝ) :
    partialSum (signedCorrection P F x s β ν) univ (lastIndex (rate n p)) =
      gCorrection P F x s + tCorrection P F x s β ν := by
  have cut : lastIndex (rate n p)+1 = truncOrder (rate n p) := by
    have h := (order_rate small).1
    unfold lastIndex at h ⊢
    unfold truncOrder
    omega
  have u := nominal_total (P:=P) (F:=F) (x:=x) (s:=s) (β:=β) (ν:=ν)
  rw [full_center law kp up fac] at u
  have e : partialSum (signedCorrection P F x s β ν) univ (lastIndex (rate n p)) =
      affinePartial (nominal P F x s β ν) (truncOrder (rate n p)) -
      affinePartial (fun J => upperIntersection F J s) (truncOrder (rate n p)) := by
    simp only [partialSum,layer,cut,affinePartial,affineLayer,signedCorrection,
      sum_sub_distrib,mul_sub]
  rw [e,u]
  ring

#print axioms nominal_center
end OrdinaryWildThreeHalves.Calibration.Endpoints
