import HD44.TrialPolyActual
import HD44.ObsPolyMinor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff Matrix
open Winner (dot freq V spatial)

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

variable {x₀ : Arr p} {r : ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

open HD44.Six.Osc.Cubic.Observed (CovArray submatch localRows maskRows mask_rows)
variable {Q : X → CovArray p} {l : X → Vec p}

def signed (D : Rows n p) (l : Vec p) (I : Finset (Fin p)) (σ : I → Bool) : Set (Vec n) :=
  {z | ∀ j : I,l j < if σ j then (∑ i,z i*D i j) else -(∑ i,z i*D i j)}

def sector (Q : CovArray p) (l : Vec p) (I : Finset (Fin p)) (σ : I → Bool) :=
  (stdPi (Fin (localRows Q I).1)).real (signed (localRows Q I).2 l I σ)

theorem sign_meas (D : Rows n p) (l : Vec p) (I : Finset (Fin p)) (σ : I → Bool) :
    MeasurableSet (signed D l I σ) := by
  unfold signed
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (by split <;> fun_prop)

theorem selected_law {F : Rows m p} {G : Rows k p} (h : ∀ i ∈ I,∀ j ∈ I,gram F i j = gram G i j)
    (l : Vec p) (σ : I → Bool) :
    (stdPi (Fin m)).real (signed F l I σ) = (stdPi (Fin k)).real (signed G l I σ) := by
  let S := {z : Vec p | ∀ j : I,l j < if σ j then z j else -z j}
  have hs : MeasurableSet S := by
    unfold S
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (by split <;> fun_prop)
  have a (m : ℕ) (E : Rows m p) : signed E l I σ =
      {z | (fun j => ∑ i,z i * maskRows E I i j) ∈ S} := by
    ext z
    simp only [S,signed,Set.mem_setOf_eq]
    apply forall_congr'
    intro j
    simp [maskRows,j.property]
  rw [a,a]
  exact law_gram (mask_rows h) S hs

def delta (D : Rows n p) (Q : CovArray p) (a : Vec p) : Square p :=
  Matrix.of fun i j => Q i j * (a i * a j) - gram D i j

theorem delta_smooth (D : Rows n p) (sq : ContDiffAt ℝ ∞ Q x) {a : X → Vec p}
    (sa : ContDiffAt ℝ ∞ a x) (i j : Fin p) :
    ContDiffAt ℝ ∞ (fun u => delta D (Q u) (a u) i j) x :=
  ((contDiffAt_pi.mp (contDiffAt_pi.mp sq i) j).mul
    ((contDiffAt_pi.mp sa i).mul (contDiffAt_pi.mp sa j))).sub contDiffAt_const

theorem delta_symm (D : Rows n p) (sym : ∀ u i j,Q u i j = Q u j i) (a : Vec p) (u : X) :
    (delta D (Q u) a)ᵀ = delta D (Q u) a := by
  ext i j
  simp only [Matrix.transpose_apply,delta,Matrix.of_apply,sym u j i,gram,
    mul_comm (D _ j),mul_comm (a j)]

theorem pullback_match (L : Tilt.Lift D I) {R : Square n} {a : Vec p} {B : CovArray p}
    (h : R * Rᵀ = 1 + extend L (delta D B a)) (ap : ∀ i,0 < a i) :
    ∀ i ∈ I,∀ j ∈ I,gram (pullback D R a) i j = B i j := by
  intro i hi j hj
  rw [pullback_cov L h hi hj,delta,Matrix.of_apply,add_sub_cancel,
    mul_div_cancel_right₀ _ (mul_ne_zero (ap i).ne' (ap j).ne')]

theorem selected_match {B : CovArray p} (h : ∀ i ∈ I,∀ j ∈ I,gram D i j = B i j) :
    submatch B I (localRows B I) := by
  have e : ∃ r, submatch B I r := ⟨⟨n,D⟩,h⟩
  rw [localRows,dif_pos e]
  exact e.choose_spec

end HD44.Six.Counts.SparseRank.TrialPoly
