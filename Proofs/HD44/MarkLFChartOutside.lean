import HD44.MarkLFChartInside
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

theorem outside_cost (reg : Regular P M Y) (hw : ∀ i,core 4 (w i)=w i)
    {z : ι → ℂ} {j : ∀ i,Fin (q i) → Fin p × Fin p}
    (qs : ∀ i,q i ≤ 3) (mass : ∑ i,‖z i‖ ≤ A)
    (room : 4*(G*D+A*51^3)*mu n p ≤ 1) (nm : 12*(N:ℝ)*mu n p ≤ 1)
    (wc : w ∉ chart Y (pad j) 51) (θ d : Vec p) (y : ℝ) :
    ‖mg Y θ d y w*expPartial N (polynomial Y z j w)‖ ≤ exp (-G*D) * charge Y θ w := by
  obtain ⟨h,hp,he,hb⟩ := stress reg hw
  have mp := mu_pos (n:=n) (p:=p)
  have mh : 1 ≤ mu n p*h := by
    by_contra! a
    exact wc ((pad_iff qs).mpr fun i s => (hb _ _).trans (by linarith))
  have ap := (sum_nonneg (s:=univ) fun i _ => norm_nonneg (z i)).trans mass
  have small : 4*(G*D + A*51^3) ≤ h := by
    apply le_of_mul_le_mul_right _ mp
    rw [mul_comm h]
    exact room.trans mh
  have len := mul_le_mul_of_nonneg_right nm hp
  have bp : 1 ≤ 51*exp (mu n p*h) := by linarith [add_one_le_exp (mu n p*h)]
  have cap (i k : Fin p) : |noiseSlot Y w i k| ≤ 51*exp (mu n p*h) :=
    (hb i k).trans (by linarith [add_one_le_exp (mu n p*h)])
  have xb : ‖polynomial Y z j w‖ ≤ A*51^3*exp (3*mu n p*h) := by
    refine (poly_bound qs bp mass (fun i s => cap _ _)).trans_eq ?_
    rw [mul_pow,←exp_nat_mul]
    push_cast
    ring_nf
  rw [norm_mul,charge_le Y θ hw]
  refine (mul_le_mul_of_nonneg_left
    (partial_bound (N:=N) (by positivity) (by positivity) xb) (exp_pos _).le).trans ?_
  rw [←exp_add,charge,mul_add]
  rcases le_total h (2*tiltScore (freq Y θ 1) w) with a|a
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le ((exp_pos _).le.trans he))
    rw [←exp_add,exp_le_exp];linarith only [a,len,small]
  · refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_
      (mul_le_mul_of_nonneg_left he (exp_pos _).le))
    rw [←exp_add,exp_le_exp];linarith only [a,len,small]

theorem chart_cost (reg : Regular P M Y) (hw : ∀ i,core 4 (w i)=w i)
    {z : ι → ℂ} {j : ∀ i,Fin (q i) → Fin p × Fin p}
    (qs : ∀ i,q i ≤ 3) (mass : ∑ i,‖z i‖ ≤ A)
    (gn : 0 ≤ G) (nl : D ≤ N) (dl : 1 ≤ D) (small : A*51^3 ≤ exp (-(G+2))*D)
    (room : 4*(G*D+A*51^3)*mu n p ≤ 1) (nm : 12*(N:ℝ)*mu n p ≤ 1)
    (θ d : Vec p) (y : ℝ) :
    ‖(chart Y (pad j) 51).indicator
      (fun v => mg Y θ d y v*Complex.exp (polynomial Y z j v)) w -
      mg Y θ d y w*expPartial N (polynomial Y z j w)‖ ≤ exp (-G*D) * charge Y θ w := by
  by_cases wc : w ∈ chart Y (pad j) 51
  · rw [Set.indicator_of_mem wc]
    exact inside reg hw qs mass gn nl dl small wc θ d y
  · rw [Set.indicator_of_not_mem wc,zero_sub,norm_neg]
    exact outside_cost reg hw qs mass room nm wc θ d y

end HD44.Six.MarkLF
