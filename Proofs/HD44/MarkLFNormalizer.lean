import HD44.MarkLFMarkBudget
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

def corrCost (M K L : ℝ) := (K+1)*L + (4+2*M)

theorem marked_cov {α b : Vec n} {u l v : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v) (lp : 0 ≤ l)
    (aa : ∑ i,α i^2 ≤ u*D)
    (bb : D * (∑ i,b i^2) ≤ v*l^2) :
    ∑ i,|α i| * b i ≤ (u+v)*l := by
  have z := sum_mul_sq_le_sq_mul_sq univ (fun i => |α i|) b
  simp only [sq_abs] at z
  apply le_of_sq_le_sq _ (by positivity)
  refine z.trans ((mul_le_mul_of_nonneg_right aa (by positivity)).trans ?_)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left bb up).trans ?_
  linarith only [mul_nonneg (sq_nonneg (u-v)) (sq_nonneg l),
    mul_nonneg (mul_nonneg up vp) (sq_nonneg l)]

def kPrice (M L : ℝ) := (21+(1+exp 21)*256)*tiltBill M L
def markPrice (M K L : ℝ) :=
  68*corrCost M K L + (145+(1+exp 21)*19652)*(4+2*M)

theorem combine_costs {α m : Vec n} {l j : ℝ}
    (hc : ∑ i,|α i| * m i ≤ corrCost M K L*l)
    (hv : ∑ i,m i^2 ≤ (4+2*M)*l)
    (ht : ∑ i,α i^2 * min 1 |α i| ≤ tiltBill M L*j) :
    (∑ i,cost (α i) (m i)) ≤
      (∑ i,α i^2)/2 + kPrice M L*j + markPrice M K L*l := by
  simp only [cost,sum_add_distrib,←sum_div,←mul_sum,mul_assoc (68:ℝ)]
  unfold kPrice markPrice
  linarith only [hc,hv,ht,mul_le_mul_of_nonneg_left hv (exp_nonneg 21),
    mul_le_mul_of_nonneg_left ht (exp_nonneg 21)]

theorem normalize_all (reg : Regular P M Y) (law : spectralBounds P κ K)
    (kn : 0 ≤ K) (ne : I.Nonempty) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (km : (I.card:ℝ) ≤ 2*logInv n p) (kd : (I.card:ℝ) ≤ Dsize n p)
    (ord : (I.card:ℝ)^3 * eps n p ≤ 1)
    (hp : 1 ≤ H) (len : (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p))
    (j : ι → Fin p × Fin p) (d : Vec p) (y : ℝ) :
    let r := radius n p I.card H
    let marks := markSize (headArr Y j) r
    (∑ i,cost (phaseCoef Y θ d y i).re (marks i)) ≤
      (∑ i,freq Y θ 1 i^2)/2 + kPrice M L*I.card + markPrice M K L*Fintype.card ι := by
  obtain ⟨a,b⟩ := mark_energy reg j hp ne len
  have mn := reg.mn
  have e : ∑ i,freq Y θ 1 i^2 ≤ (K+1)*L*((I.card:ℝ)*Dsize n p) := by
    rw [mul_assoc]
    exact (freq_energy reg law ht kd).trans (mul_le_mul_of_nonneg_left tp (by positivity))
  have v := marked_cov (show 0 ≤ (K+1)*L by positivity) (show 0 ≤ 4+2*M by positivity) (Nat.cast_nonneg (Fintype.card ι)) e b
  simp only [re_coef]
  exact combine_costs v a (alpha_error reg ne ht ln tp km ord)

end HD44.Six.MarkLF
