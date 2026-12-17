import HD44.TrialPolyFaces
import HD44.ProbeGram
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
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

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

def scatterAt (Y : Rows n p) (x : Arr p) (j k : Fin p) :=
  gram (trim Y) j k + 17*(x (j,k)+x (k,j)) / (mu n p)^2

def interpolate (Y : Rows n p) (ξ : Vec n) (v : ℝ) : Rows n p :=
  weighted (trim Y) (fun i => √(1-v+v*ξ i ^ 2))

theorem interpolate_gram (Y : Rows n p) (ξ : Vec n) {v : ℝ} (hv : v ∈ unitSeg)
    (j k : Fin p) :
    gram (interpolate Y ξ v) j k = (1-v)*gram (trim Y) j k +
      v*gram (weighted (trim Y) ξ) j k := by
  simp only [interpolate,gram,weighted,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : 0 ≤ 1-v+v*ξ i^2 := add_nonneg (sub_nonneg.mpr hv.2)
    (mul_nonneg hv.1 (sq_nonneg _))
  rw [mul_mul_mul_comm,Real.mul_self_sqrt h]
  ring

theorem scatter_direction (Y : Rows n p) (ξ : Vec n) (v : ℝ) (j k : Fin p) :
    scatterAt Y (v • direction Y ξ) j k =
      (1-v)*gram (trim Y) j k + v*gram (weighted (trim Y) ξ) j k := by
  have sym (D : Rows n p) : gram D k j = gram D j k := by
    simp only [gram,mul_comm (D _ k)]
  simp only [scatterAt,Pi.smul_apply,smul_eq_mul,direction,covar,fitSlot,noiseSlot,sym]
  have mp := mu_pos (n:=n) (p:=p)
  field_simp
  ring

theorem scatter_endpoint (Y : Rows n p) (ξ : Vec n) :
    scatterAt Y (direction Y ξ) = gram (weighted (trim Y) ξ) := by
  funext j k
  simpa using scatter_direction Y ξ 1 j k

def masked (D : Rows n p) (I : Finset (Fin p)) : Rows n p :=
  fun i j => if j ∈ I then D i j else 0

theorem mask_hit (D : Rows n p) (I : Finset (Fin p)) (r : ℝ) :
    hits (masked D I) r I = hits D r I := by
  unfold hits
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  simp [linCol,columnNorm,masked,hj]

theorem hits_minor (eq : ∀ i ∈ I,∀ j ∈ I, gram D i j = gram E i j) (r : ℝ) :
    hits D r I = hits E r I := by
  have h : gram (masked D I) = gram (masked E I) := by
    funext i j
    by_cases a : i ∈ I
    · by_cases b : j ∈ I
      · simpa only [gram,masked,a,b,if_true] using eq i a j b
      · simp [gram,masked,b]
    · simp [gram,masked,a]
  rw [←mask_hit D I,←mask_hit E I,hits_gram h]

end HD44.Six.Counts.SparseRank.TrialPoly
