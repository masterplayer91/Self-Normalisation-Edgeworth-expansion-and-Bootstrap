import HD44.MarkLFChartPrice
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

theorem costPair_value (Y : Rows n p) (hw : ∀ i,core 4 (w i)=w i) (s : ℝ) (j k : Fin p) :
    costPair Y s j k w = exp (fluctuations (rowcoef Y s j k) w / 17) := by
  simp only [costPair,Mill.total,noise,hw,←sum_div,fluctuations]
  norm_num

theorem stress_le (Y : Rows n p) (hw : ∀ i,core 4 (w i)=w i) (j k : Fin p) :
    exp (|fluctuations (rowcoef Y (mu n p) j k) w| / 17) ≤ costPairs Y w := by
  let c := fun i l => costPair Y (mu n p) i l w + costPair Y (-mu n p) i l w
  have cn (i l) : 0 ≤ c i l := add_nonneg (exp_pos _).le (exp_pos _).le
  refine le_trans ?_ (single_le_sum
    (f:=fun i => ∑ l,c i l) (fun _ _ => sum_nonneg fun _ _ => cn _ _) (mem_univ j))
  refine le_trans ?_ (single_le_sum (f:=c j) (fun _ _ => cn _ _) (mem_univ k))
  have eq : fluctuations (rowcoef Y (-mu n p) j k) w =
      -fluctuations (rowcoef Y (mu n p) j k) w := by
    simp only [fluctuations,rowcoef,HD44.Six.pair,neg_mul,sum_neg_distrib]
  unfold c
  rw [costPair_value Y hw,costPair_value Y hw,eq]
  rcases le_total 0 (fluctuations (rowcoef Y (mu n p) j k) w) with a|a
  · rw [abs_of_nonneg a]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos a]
    exact le_add_of_nonneg_left (exp_pos _).le

theorem stress (reg : Regular P M Y) (hw : ∀ i,core 4 (w i) = w i) :
    ∃ h : ℝ, 0 ≤ h ∧ exp h ≤ costPairs Y w ∧
      ∀ j k,|noiseSlot Y w j k| ≤ 34 + 17*mu n p*h := by
  let f := fun b : Fin p × Fin p => |fluctuations (rowcoef Y (mu n p) b.1 b.2) w|/17
  obtain ⟨b,_,mx⟩ := exists_max_image univ f univ_nonempty
  refine ⟨f b,by unfold f;positivity,stress_le Y hw b.1 b.2,?_⟩
  intro j k
  have a : ∀ i, |w i| ≤ 4 := fun i => by rw [←hw i]; exact cap_core (by norm_num) _
  have id : mu n p * (gram (weighted (tiny Y) w) j k - gram (tiny Y) j k) =
      fluctuations (rowcoef Y (mu n p) j k) w := by
    unfold gram fluctuations rowcoef HD44.Six.pair weighted tiny
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intros;ring
  have z : |fluctuations (rowcoef Y (mu n p) j k) w|/17 ≤ f b := mx (j,k) (mem_univ _)
  rw [←id,abs_mul,abs_of_pos mu_pos] at z
  have ht := mul_le_mul_of_nonneg_left (abs_sub_le
    (gram (weighted (trim Y) w) j k - gram (trim Y) j k)
    (gram (weighted (tiny Y) w) j k - gram (tiny Y) j k) 0) (sq_nonneg (mu n p))
  simp only [sub_zero,mul_add] at ht
  have hi (d : Fin p) : bigSquares Y d ≤ 1 := by
    have h := (Correction.radius_small reg d).trans reg.width
    unfold Correction.radius at h
    linarith [mul_nonneg (zero_le_one.trans (cm reg.mn)) (eps_pos (n:=n) (p:=p)).le]
  rw [noiseSlot,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left z (mu_pos (n:=n) (p:=p)).le,ht,hi j,hi k,
    Counts.SparseRank.noise_tail_slots reg.rs Y a j k]

end HD44.Six.MarkLF
