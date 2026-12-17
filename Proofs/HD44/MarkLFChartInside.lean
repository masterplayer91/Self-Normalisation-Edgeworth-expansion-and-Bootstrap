import HD44.MarkLFChartMax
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

def pad (j : ∀ i, Fin (q i) → Fin p × Fin p) : Labels ι p :=
  fun i r => if h : r.val < q i then some (j i ⟨r.val,h⟩) else none

theorem pad_iff {j : ∀ i, Fin (q i) → Fin p × Fin p} (qs : ∀ i,q i ≤ 3) :
    w ∈ chart Y (pad j) 51 ↔
      ∀ i s, |noiseSlot Y w (j i s).1 (j i s).2| ≤ 51 := by
  constructor
  · intro a i s
    have h := a i ⟨s.val,s.isLt.trans_le (qs i)⟩
    simpa [realized,pad,s.isLt,atomValue] using h
  · intro a i s
    by_cases h : s.val < q i
    · simpa [realized,pad,h,atomValue] using a i ⟨s.val,h⟩
    · norm_num [realized,pad,h,atomValue]

def charge (Y : Rows n p) (θ : Vec p) (w : Vec n) :=
  exp (2*tiltScore (freq Y θ 1) w) + costPairs Y w

theorem charge_le (Y : Rows n p) (θ : Vec p)
    (hw : ∀ i,core 4 (w i)=w i) (d : Vec p) (y : ℝ) :
    ‖mg Y θ d y w‖ = exp (tiltScore (freq Y θ 1) w) := by
  have h := linear_dot Y θ 1 w
  rw [one_mul] at h
  simp [mg,Complex.norm_exp,Uniform.Cubic.pair,tiltScore,Mill.total,lin,hw,h]

theorem inside (reg : Regular P M Y) (hw : ∀ i,core 4 (w i)=w i)
    {z : ι → ℂ} {j : ∀ i,Fin (q i) → Fin p × Fin p}
    (qs : ∀ i,q i ≤ 3) (mass : ∑ i,‖z i‖ ≤ A)
    (gn : 0 ≤ G) (nl : D ≤ N) (dl : 1 ≤ D) (small : A*51^3 ≤ exp (-(G+2))*D)
    (wc : w ∈ chart Y (pad j) 51) (θ d : Vec p) (y : ℝ) :
    ‖mg Y θ d y w*Complex.exp (polynomial Y z j w) -
      mg Y θ d y w*expPartial N (polynomial Y z j w)‖ ≤ exp (-G*D) * charge Y θ w := by
  rw [←mul_sub,norm_mul,charge_le Y θ hw,mul_comm (exp _)]
  refine mul_le_mul (exp_remainder gn nl dl
    ((poly_bound qs (by norm_num) mass ((pad_iff qs).mp wc)).trans small))
    ?_ (exp_pos _).le (exp_pos _).le
  obtain ⟨h,hp,he,_⟩ := stress reg hw
  unfold charge
  rcases le_total 0 (tiltScore (freq Y θ 1) w) with a|a
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) ((exp_pos _).le.trans he)
  · exact le_add_of_nonneg_of_le (exp_pos _).le ((exp_le_exp.mpr (a.trans hp)).trans he)

end HD44.Six.MarkLF
