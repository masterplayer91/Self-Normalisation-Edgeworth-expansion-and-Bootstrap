import HD44.MarkLFFourth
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

def noiseBlock (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (j : ι → Fin p × Fin p) (w : Vec n) :=
  Complex.exp (Uniform.Cubic.pair
    (∑ m,θ m*fitLinear Y m w) (y*(∑ m,d m*fitLinear Y m w))) *
  ∏ r,(noiseSlot Y w (j r).1 (j r).2:ℂ)

def choose (j : ι → Fin p × Fin p) (S : Finset ι) : S → Fin p × Fin p :=
  fun r => j r

theorem all_splits (Y : Rows n p) (θ d : Vec p) (y : ℝ)
    (j : ι → Fin p × Fin p) (w : Vec n) :
    noiseBlock Y θ d y j w = ∑ S ∈ (univ : Finset ι).powerset,
      marked Y θ d y (choose j S) (choose j (univ \ S)) w := by
  have eq (r) : (noiseSlot Y w (j r).1 (j r).2 : ℂ) =
      (coreSlot Y w (j r) : ℂ) + (tailSlot Y w (j r) : ℂ) := by
    unfold tailSlot;push_cast;ring
  unfold noiseBlock
  simp_rw [eq]
  rw [prod_add,mul_sum]
  apply sum_congr rfl
  intro S _
  unfold marked choose
  rw [mul_assoc]
  congr 1
  have a (f : ι → ℂ) (U : Finset ι) : ∏ i ∈ U,f i = ∏ i : U,f i :=
    Finset.prod_subtype U (fun _ => Iff.rfl) f
  rw [a (fun r => (coreSlot Y w (j r) : ℂ)) S,
    a (fun r => (tailSlot Y w (j r) : ℂ)) (univ \ S)]

theorem noise_integrable (hv : ν = W₁ ∨ ν = W₂) (Y : Rows n p)
    (θ d : Vec p) (y : ℝ) (j : ι → Fin p × Fin p) :
    Integrable (noiseBlock Y θ d y j) (sample ν n) := by
  rw [show noiseBlock Y θ d y j = _ from funext (all_splits Y θ d y j)]
  exact integrable_finset_sum _ (fun _ _ => marked_int hv _ _ _ _ _ _)

def factorPrice (H M K L : ℝ) := exp (markPrice M K L)*H + exp 1*34

theorem mixed_power {x : ℝ} (hp : 1 ≤ H) (xp : 0 ≤ x) (xb : x ≤ b)
    (u : ℝ) (l s : ℕ) :
    exp (u+markPrice M K L*l+s)*(H*x)^l*(34*b)^s ≤
    exp u * ((exp (markPrice M K L)*H*b)^l * (exp 1*34*b)^s) := by
  have bp := xp.trans xb
  have h := zero_lt_one.trans_le hp
  have e := pow_le_pow_left₀ (mul_nonneg h.le xp) (mul_le_mul_of_nonneg_left xb h.le) l
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (exp_pos _).le)
    (by positivity : 0 ≤ (34*b)^s)).trans_eq ?_
  rw [exp_add,exp_add,mul_comm (markPrice M K L),exp_nat_mul,
    show exp (s:ℝ) = exp 1 ^ s by rw [←exp_nat_mul,mul_one]]
  simp only [mul_pow]
  ring

theorem power_sum (b H M K L u : ℝ) (ι : Type) [Fintype ι] :
    ∑ S ∈ (univ : Finset ι).powerset,exp u *
      ((exp (markPrice M K L)*H*b)^S.card * (exp 1*34*b)^(univ \ S).card) =
    exp u * (factorPrice H M K L)^Fintype.card ι * b^Fintype.card ι := by
  have e := Finset.prod_add (fun _ : ι => exp (markPrice M K L)*H*b)
    (fun _ : ι => exp 1*34*b) univ
  simp only [prod_const,card_univ] at e
  rw [←mul_sum,←e,factorPrice,←add_mul,mul_pow,mul_assoc]

end HD44.Six.MarkLF
