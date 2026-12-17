import HD44.MarkLFExpRem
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

def costPair (x : Rows n p) (s : ℝ) (j k : Fin p) (w : Vec n) : ℝ :=
  exp (Mill.total (fun i => noise 4 (rowcoef x s j k i)) w)

theorem costPair_int (x : Rows n p) (s : ℝ) (j k : Fin p) :
    Integrable (costPair x s j k) (sample ν n) :=
  (bd_total (fun i => noise_bd (by norm_num : (0:ℝ) < 4) (rowcoef x s j k i))).ex.int _

theorem costPair_avg {x : Rows n p} (wt : Weight ν) (hv : ν = W₁ ∨ ν = W₂)
    (g : Mill.design P M x) (sv : |s|=mu n p) (j k : Fin p) :
    ∫ w,costPair x s j k w ∂sample ν n ≤ exp (coreBound n p M) := by
  have ru (i) : |rowcoef x s j k i| ≤ 1 := by
    rw [rowcoef,HD44.Six.pair,abs_mul,sv]
    exact prod_scale mu_pos core_id _ _
  refine (prod_mgf (rep n ν) (c:=fun i => rowcoef x s j k i ^2)
    (Y:=fun i => noise 4 (rowcoef x s j k i))
    (fun i => noise_mgf wt (by norm_num) (law_bound hv) (ru i))).trans (exp_le_exp.mpr ?_)
  have q := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    show rowcoef x s j k i ^2 ≤ mu n p ^2 *
      (core (Hcore n p) (x i j)^4 + core (Hcore n p) (x i k)^4)/2 from by
      rw [rowcoef,HD44.Six.pair,mul_pow,←sq_abs s,sv]
      nlinarith only [mul_nonneg (sq_nonneg (mu n p))
        (sq_nonneg ((core (Hcore n p) (x i j))^2-(core (Hcore n p) (x i k))^2))]
  rw [←Finset.sum_div,←mul_sum,sum_add_distrib,mul_add] at q
  linarith only [q,g.2.1 j,g.2.1 k]

def costPairs (Y : Rows n p) (w : Vec n) :=
  ∑ i,∑ j,(costPair Y (mu n p) i j w + costPair Y (-mu n p) i j w)

theorem costPairs_int (Y : Rows n p) : Integrable (costPairs Y) (sample ν n) :=
  integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (costPair_int Y _ i j).add (costPair_int Y _ i j)

theorem costPairs_avg (wt : Weight ν) (hv : ν = W₁ ∨ ν = W₂) (g : Mill.design P M Y) :
    ∫ w,costPairs Y w ∂sample ν n ≤ 2*(p:ℝ)^2*exp (coreBound n p M) := by
  have pos := mu_pos (n:=n) (p:=p)
  unfold costPairs
  have i₁ (i j : Fin p) : Integrable (fun w => costPair Y (mu n p) i j w +
      costPair Y (-mu n p) i j w) (sample ν n) :=
    (costPair_int Y _ i j).add (costPair_int Y _ i j)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => i₁ i j)]
  refine le_trans ?_ (show (∑ _ : Fin p,∑ _ : Fin p,
    (exp (coreBound n p M)+exp (coreBound n p M))) ≤ _ by simp;ring_nf;exact le_rfl)
  apply sum_le_sum
  intro i _
  rw [integral_finset_sum _ (fun j _ => i₁ i j)]
  apply sum_le_sum
  intro j _
  rw [integral_add (costPair_int ..) (costPair_int ..)]
  exact add_le_add (costPair_avg wt hv g (abs_of_pos pos) i j)
    (costPair_avg wt hv g (by rw [abs_neg,abs_of_pos pos]) i j)

end HD44.Six.MarkLF
