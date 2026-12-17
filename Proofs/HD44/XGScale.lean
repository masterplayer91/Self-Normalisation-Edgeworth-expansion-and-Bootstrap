import HD44.XGEnergyPair
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

def boundary (I : Finset (Fin p)) (θ : Vec p) (v : I → ℝ) (c : ℝ) : ℂ :=
  ∑ j : I, Uniform.Cubic.pair (θ j) (v j) * (c:ℂ)

def scaleArg (P : RowLaw p) (F : Mat p) (I : Finset (Fin p)) (κ c r : ℝ)
    (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) : ℂ :=
  let s := selectSigns I u
  let θ := canonicalTilt P I s κ y.1
  ((r:ℂ)^2-1)*Pop.variance F I s θ y.2/2 - ((r:ℂ)-1)*boundary I θ y.2 c

def scaleWave (P : RowLaw p) (F : Mat p) (I : Finset (Fin p)) (κ c r : ℝ)
    (u : I → Bool) (x v : I → ℝ) : ℂ :=
  gaussianWave P I κ u x v * Complex.exp (scaleArg P F I κ c r u (x,v))

def scaleShift (r c : ℝ) (x : I → ℝ) : I → ℝ :=
  r • x - r⁻¹ • (x + fun _ => (r-1)*c)

theorem scaleShift_pair {r : ℝ} (rp : 0 < r) (x w : I → ℝ) (c : ℝ) :
    (∑ j : I, (r*w j) * scaleShift r c x j) =
      (r^2-1)* (∑ j : I,w j*x j) - (r-1)*(∑ j : I,w j*c) := by
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [scaleShift,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

theorem boundary_repr (I : Finset (Fin p)) (θ : Vec p) (v : I → ℝ) (c : ℝ) :
    boundary I θ v c = Uniform.Cubic.pair (∑ j : I, θ j * c) (∑ j : I, v j*c) := by
  simp only [boundary,Uniform.Cubic.pair,Complex.ofReal_sum,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by push_cast;ring

theorem scaleWave_point (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    {r : ℝ} (rp : 0 < r) (c : ℝ) (u : I → Bool) (x v : I → ℝ) :
    scaleWave P F I κ c r u x v =
    let m := scaleShift r c x
    gaussianWave P I κ u (r • x) (r • v) * Complex.exp (Uniform.Cubic.pair
      (∑ j : I,canonicalTilt P I (selectSigns I u) κ (r • x) j * m j) (∑ j : I,(r • v) j*m j)) := by
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec kp law I (s:=selectSigns I u) (fun i _ => select_abs I u i) x
  simp only [scaleWave,gaussianWave,gaussEnvelope,energy_scale,quad_scale fac,
    scaleArg,variance_eq fac ht th,boundary_repr]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  rw [scaleShift_pair rp x (fun j : I => canonicalTilt P I (selectSigns I u) κ x j),scaleShift_pair rp]
  simp only [Tiles.Gauss.cov_energy ht,dotProduct,Complex.ofReal_exp,←Complex.exp_add,
    Uniform.Cubic.pair]
  congr 1
  push_cast
  ring

end HD44.Six.Counts.SparseRank.Pop
