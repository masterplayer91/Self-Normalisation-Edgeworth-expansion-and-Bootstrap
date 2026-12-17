import HD44.MarkLFNumerator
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

abbrev freq (Y : Rows n p) (v : Vec p) (y : ℝ) := Uniform.Cubic.frequency Y v y

theorem extra_square (rs : goalRate n p < 1) (Y : Rows n p) (i : Fin n) (j : Fin p) :
    (trim Y i j-tiny Y i j)^2 =
      extraSq (Hcore n p) (HD44.Six.cutoff n p) (Y i j) := by
  have h := core_le_cut rs
  unfold trim tiny core extraSq
  split_ifs <;> simp_all <;> linarith

theorem alpha_rest (reg : Regular P M Y) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (km : (I.card:ℝ) ≤ 2*logInv n p) :
    ∑ i,(freq Y θ 1 i-smallAlpha Y θ i)^2 ≤ L*I.card*(2*(4+2*M)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let e := fun (i : Fin n) (j : Fin p) => (trim Y i j-tiny Y i j)^2
  have row (i) : (freq Y θ 1 i-smallAlpha Y θ i)^2 ≤
      L*I.card*(mu n p^2 * ∑ j ∈ I,e i j) := by
    have b := sum_mul_sq_le_sq_mul_sq I θ (fun j => trim Y i j-tiny Y i j)
    have a : (∑ j ∈ I,θ j^2) ≤ L*((I.card:ℝ)*Dsize n p) :=
      (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans tp
    rw [freq,Uniform.Cubic.frequency,smallAlpha,←mul_sub,project_on _ ht,project_on _ ht,
      ←sum_sub_distrib,mul_pow,div_pow,one_pow,Real.sq_sqrt np.le]
    simp only [←mul_sub]
    refine (mul_le_mul_of_nonneg_left
      (b.trans (mul_le_mul_of_nonneg_right a (by positivity)))
        (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq ?_
    unfold e
    rw [←mu_sq]
    field_simp
    ring
  refine (sum_le_sum (s:=univ) (fun i _ => row i)).trans ?_
  rw [←mul_sum,←mul_sum,sum_comm,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold e
  simp_rw [extra_square reg.rs,extra_id]
  have lg := log_pos reg.rs
  apply le_of_mul_le_mul_left _ lg
  rw [mul_sum]
  have t := sum_le_sum (s:=I) fun j _ => (tail_bounds reg.reg reg.rs j).1
  rw [sum_const,nsmul_eq_mul] at t
  have mn := reg.mn
  linarith only [t,mul_le_mul_of_nonneg_right km (show 0 ≤ 4+2*M by positivity)]

theorem split_scalar (x y : ℝ) : x^2*min 1 |x| ≤ 8*|y|^3 + 4*(x-y)^2 := by
  rcases le_total |x| (2*|y|) with h|h
  · have q := pow_le_pow_left₀ (abs_nonneg _) h 3
    rw [show |x|^3 = x^2*|x| by rw [pow_succ,sq_abs]] at q
    linarith only [q, mul_le_mul_of_nonneg_left (min_le_right 1 |x|) (sq_nonneg x),sq_nonneg (x-y)]
  · have g : |x| ≤ 2*|x-y| := by
      linarith [abs_sub_abs_le_abs_sub x y]
    have q := pow_le_pow_left₀ (abs_nonneg _) g 2
    rw [sq_abs,mul_pow,sq_abs] at q
    linarith only [q,mul_le_mul_of_nonneg_left (min_le_left 1 |x|) (sq_nonneg x),
      show 0 ≤ |y|^3 by positivity]

def tiltBill (M L : ℝ) := 8*(L+1)^3*(5+2*M)+8*L*(4+2*M)

theorem alpha_error (reg : Regular P M Y) (ne : I.Nonempty) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (km : (I.card:ℝ) ≤ 2*logInv n p) (ord : (I.card:ℝ)^3 * eps n p ≤ 1) :
    ∑ i,(freq Y θ 1 i)^2 * min 1 |freq Y θ 1 i| ≤ tiltBill M L*I.card := by
  refine (sum_le_sum (s:=univ) (fun i _ =>
    split_scalar (freq Y θ 1 i) (smallAlpha Y θ i))).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  unfold tiltBill
  linarith only [small_sum reg ne ht ln tp ord,alpha_rest reg ht ln tp km]

end HD44.Six.MarkLF
