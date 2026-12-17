import HD44.MarkLFChartEstimate
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

variable [Fintype ι] [Fintype ι']
variable {Z : Fin n → ℂ} {F : ι → Fin n → ℝ} {T : ι' → Fin n → ℝ}

open Correction
open Counts.SparseRank (noiseSlot order)
variable [NeZero n] [NeZero p] {Y : Rows n p} {I : Finset (Fin p)} {d θ : Vec p}
variable {m D y U G H : ℝ}
set_option linter.unusedSectionVars false

open Counts.SparseRank (fitLinear)

variable {c₀ g τ : ℝ}

variable {N : ℕ} {q : ι → ℕ} {w : Vec n}

theorem pad_prod (Y : Rows n p) (w : Vec n) (j : ∀ i, Fin (q i) → Fin p × Fin p)
    (qs : ∀ i,q i ≤ 3) (i : ι) :
    ∏ s,realized Y (pad j) w i s = ∏ s,noiseSlot Y w (j i s).1 (j i s).2 := by
  let f (s : Fin (q i)) : Fin 3 := ⟨s.val,s.isLt.trans_le (qs i)⟩
  rw [←prod_subset (subset_univ (univ.image f)) (f:=fun s => realized Y (pad j) w i s)]
  · rw [prod_image]
    · apply prod_congr rfl
      intro s _
      simp [f,realized,pad,s.isLt,atomValue]
    · intro a _ b _ eq
      exact Fin.ext (congrArg (fun v : Fin 3 => v.val) eq)
  · intro s _ h
    have g : ¬ s.val < q i := fun b => h (mem_image.mpr ⟨⟨s.val,b⟩,mem_univ _,rfl⟩)
    simp [realized,pad,g,atomValue]

def faceCoef (n : ℕ) (a : Fin p → ι → ℝ) (θ d : Vec p) (y : ℝ) (i : ι) :=
  Uniform.Cubic.pair (contract a θ 1 (√(Dsize n p)) i) (contract a d y (√(Dsize n p)) i)

theorem poly_pair (Y : Rows n p) (w : Vec n) (j : ∀ i, Fin (q i) → Fin p × Fin p)
    (qs : ∀ i,q i ≤ 3) (r t : ι → ℝ) :
    polynomial Y (fun i => Uniform.Cubic.pair (r i) (t i)) j w =
      Uniform.Cubic.pair (poly r (realized Y (pad j) w)) (poly t (realized Y (pad j) w)) := by
  unfold poly polynomial Uniform.Cubic.pair
  simp_rw [pad_prod Y w j qs]
  push_cast
  rw [sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intros;ring

theorem face_chart (Y : Rows n p) (θ d s : Vec p) (y : ℝ) (ν : ProbabilityMeasure ℝ)
    (a : Fin p → ι → ℝ) (j : ∀ i,Fin (q i) → Fin p × Fin p)
    (qs : ∀ i,q i ≤ 3) :
    faceWave Y (pad j) a s θ d y ν =
    chartTransform Y (signDir s θ) (signDir s d) y ν (faceCoef n a θ d y) j := by
  unfold faceWave chartTransform
  apply integral_congr_ae
  filter_upwards with w
  have h := contracted_score Y (pad j) a s θ 1 w
  rw [one_mul] at h
  rw [h,contracted_score,mg,←Complex.exp_add,linear_dot,linear_dot,one_mul]
  unfold faceCoef
  rw [poly_pair Y w j qs]
  unfold Uniform.Cubic.pair
  push_cast
  congr 1;ring

end HD44.Six.MarkLF
