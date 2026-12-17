import HD44.GaussShift
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

def margin (n p : ℕ) := (2+4*dens0)*√(Dsize n p)

theorem margin_prop : 4*dens0 ≤ margin n p ∧ Dsize n p ≤ (margin n p)^2/2 := by
  have h := size_lb (n:=n) (p:=p)
  have r := dens0_pos
  have z : 1 ≤ √(Dsize n p) := Real.one_le_sqrt.mpr h
  unfold margin
  constructor
  · nlinarith
  · rw [mul_pow, sq_sqrt (by linarith : 0 ≤ Dsize n p)]
    nlinarith [mul_nonneg (show 0 ≤ (2+4*dens0)^2-2 by nlinarith) (show 0 ≤ Dsize n p by linarith)]

theorem tail_margin : (p:ℝ)*gaussTail (margin n p) ≤ 1/2 := by
  obtain ⟨u,v⟩ := margin_prop (n:=n) (p:=p)
  have dp := dens0_pos
  have hp : 0 < margin n p := by linarith
  have z : p*exp (-(margin n p)^2/2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pdim (n:=n)) (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_one_iff];linarith
  refine (mul_le_mul_of_nonneg_left (gauss_price hp) (Nat.cast_nonneg p)).trans ?_
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left z dp.le]

theorem obs_meas (F : Mat p) (j : Fin p) : Measurable fun x : Vec p => F.mulVec x j := by
  unfold Matrix.mulVec dotProduct
  fun_prop

theorem bulk (std : standardRows P) (fac : Factor P F) :
    1/2 ≤ (freq p).real {x | ∀ j,|F.mulVec x j| ≤ margin n p} := by
  let e := fun j : Fin p => {x : Vec p | margin n p < |F.mulVec x j|}
  have h (j : Fin p) : MeasurableSet (e j) := measurableSet_lt measurable_const (obs_meas F j).abs
  have g (j : Fin p) : (freq p).real (e j) = gaussTail (margin n p) := by
    rw [←singleton std fac j,joint_eq]
    simp only [mem_singleton,forall_eq]
    rfl
  have t := measureReal_iUnion_fintype_le (μ:=freq p) e
  simp only [g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have eq : {x : Vec p | ∀ j,|F.mulVec x j| ≤ margin n p} = (⋃ j,e j)ᶜ := by
    ext; simp [e]
  rw [eq,measureReal_compl (MeasurableSet.iUnion h)]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one] at *
  linarith [tail_margin (n:=n) (p:=p)]

def orthant (F : Mat p) (q : ℝ) (I : Finset (Fin p)) (σ : Vec p) : Set (Vec p) :=
  {x : Vec p | ∀ j ∈ I, q < σ j * F.mulVec x j}

theorem orthant_meas (F : Mat p) (q : ℝ) (I : Finset (Fin p)) (σ : Vec p) :
    MeasurableSet (orthant F q I σ) := by
  have e : orthant F q I σ = ⋂ j ∈ I,{x : Vec p | q < σ j * F.mulVec x j} := by
    ext;simp [orthant]
  rw [e];exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_const.mul (obs_meas F j))

end Counts
end HD44.Six
