import HD44.WYProbe
import HD44.WYScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}

/-- Homogenize the three probes to the same total degree nine. -/
def probeTriple (d a b P T Q U : ℂ) : ℂ × ℂ × ℂ :=
  (d^5 * c4 a (d*P) (d^3*Q),
   d^3 * c33 a b (d*P) (d*T) (d^3*U),
   d^5 * c22 a (d*P) (d^3*Q))

theorem probeTriple_scale (d a b P T Q U : ℂ) :
    probeTriple d (d*a) (d*b) (d*P) (d*T) (d*Q) (d*U) =
      d^9 • probeTriple 1 a b P T Q U := by
  simp only [probeTriple,c4,c33,c22,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext
  · dsimp only; ring
  · apply Prod.ext <;> dsimp only <;> ring

def probePack (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (x v : I → ℝ) (d : ℝ) (u : I → Bool) (i j : Fin n) :=
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ x
  let a := amp Y I s θ v
  let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
  let P := scatter1 Y z
  let Q := scatter2 Y z
  probeTriple d (a i) (a j) (P i) (P j) (Q i i) (Q i j + Q j i)

theorem probePack_scale (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (x v : I → ℝ) (d : ℝ) (u : I → Bool) (i j : Fin n) :
    probePack Y q t I κ (d • x) (d • v) d u i j =
      (d:ℂ)^9 • probePack Y q t I κ x v 1 u i j := by
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ x
  let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
  have e : MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t))
      (d • θ) (d • extendI I v) 1 = fun b => (d:ℂ) * z b :=
    funext (fun _ => faceCoef_smul ..)
  have p (i) : scatter1 Y (fun b => (d:ℂ) * z b) i = (d:ℂ) * scatter1 Y z i := by
    simp only [scatter1,mul_sum,mul_assoc]
  have w (i j) : scatter2 Y (fun b => (d:ℂ) * z b) i j = (d:ℂ) * scatter2 Y z i j := by
    simp only [scatter2,mul_sum,mul_assoc]
  unfold probePack
  dsimp only
  rw [map_smul,extend_scale,e,p,p,w,w,w,amp_smul,amp_smul,←mul_add,Complex.ofReal_one,
    probeTriple_scale]


theorem probeTriple_cont {α : Type} [TopologicalSpace α] {d a b P T Q U : α → ℂ}
    (hd : Continuous d) (ha : Continuous a) (hb : Continuous b)
    (hP : Continuous P) (hT : Continuous T) (hQ : Continuous Q) (hU : Continuous U) :
    Continuous (fun x => probeTriple (d x) (a x) (b x) (P x) (T x) (Q x) (U x)) := by
  unfold probeTriple c4 c33 c22
  fun_prop

theorem probePack_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) :
    Continuous (fun y : ((I → ℝ) × (I → ℝ)) × ℝ =>
      probePack Y q t I κ y.1.1 y.1.2 y.2) := by
  apply continuous_pi
  intro u
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let s := selectSigns I u
  have ma (i : Fin n) := (continuous_apply i).comp
    (amp_cont Y I s (canonicalTilt Y I s κ).continuous)
  have cZ := probe_coef_cont Y q t I κ u
  have cP (i) := (scatter1_cont Y i).comp cZ
  have cQ (i j) := (scatter2_cont Y i j).comp cZ
  exact probeTriple_cont (Complex.continuous_ofReal.comp continuous_snd)
    ((ma i).comp continuous_fst) ((ma j).comp continuous_fst)
    ((cP i).comp continuous_fst) ((cP j).comp continuous_fst)
    ((cQ i i).comp continuous_fst) (((cQ i j).add (cQ j i)).comp continuous_fst)

end HD44.Six.Counts.SparseRank.Tiles
