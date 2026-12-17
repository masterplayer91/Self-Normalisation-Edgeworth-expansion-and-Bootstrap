import HD44.MarkLFSlots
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

def smallAlpha (Y : Rows n p) (θ : Vec p) (i : Fin n) :=
  (1/√(n:ℝ))*project (tiny Y) θ i

theorem alpha_scale (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) :
    (1/√(n:ℝ))*(∑ j,|θ j|) ≤ (L+1)*I.card*mu n p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine (mul_le_mul_of_nonneg_left (l1_tilt ht tp ln) (by positivity : 0 ≤ 1/√(n:ℝ))).trans_eq ?_
  rw [mu,Real.sqrt_div (zero_le_one.trans size_lb)]
  ring

theorem alpha_row (Y : Rows n p) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (i : Fin n) (H : ℝ)
    (hp : 0 ≤ H) (hc : ∀ j ∈ I,|tiny Y i j| ≤ H) :
    |smallAlpha Y θ i| ≤ (L+1)*I.card*mu n p*H := by
  rw [smallAlpha,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/√(n:ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (alpha_scale ht ln tp) hp)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [project_on _ ht,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc j hj) (abs_nonneg _)

theorem small_sum (reg : Regular P M Y) (ne : I.Nonempty) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ord : (I.card:ℝ)^3 * eps n p ≤ 1) :
    ∑ i,|smallAlpha Y θ i|^3 ≤ (L+1)^3 * (5+2*M)*I.card := by
  have mn := reg.mn
  have kp : (1:ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
  have mp := mu_pos (n:=n) (p:=p)
  have row (i : Fin n) : |smallAlpha Y θ i|^3 ≤
      ((L+1)*I.card*mu n p)^3 * (1+∑ j ∈ I,(tiny Y i j)^4) := by
    obtain ⟨j,hj,mx⟩ := exists_max_image I (fun j => |tiny Y i j|) ne
    have a := pow_le_pow_left₀ (abs_nonneg _) (alpha_row Y ht ln tp i _ (abs_nonneg _) mx) 3
    rw [mul_pow] at a
    refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have b := single_le_sum (s:=I) (f:=fun j => (tiny Y i j)^4) (fun _ _ => by positivity) hj
    have e : |tiny Y i j|^3 ≤ 1 + (tiny Y i j)^4 := by
      rcases le_total |tiny Y i j| 1 with g|g
      · exact (pow_le_one₀ (abs_nonneg _) g).trans (le_add_of_nonneg_right (by positivity))
      · have h := pow_le_pow_right₀ g (show 3 ≤ 4 by decide)
        rw [show |tiny Y i j|^4 = (tiny Y i j)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]] at h
        linarith
    exact e.trans (add_le_add le_rfl b)
  have c (j : Fin p) : (∑ i,tiny Y i j^4) ≤ (4+2*M)*n := by
    apply le_of_mul_le_mul_left _ (pow_pos mp 2)
    refine (reg.reg.2.1 j).trans ?_
    rw [coreBound,←mu_sq]
    exact le_of_eq (by ring)
  have b := sum_le_sum (s:=I) (fun j _ => c j)
  rw [sum_const,nsmul_eq_mul] at b
  refine (sum_le_sum (s:=univ) (fun i _ => row i)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_comm (s:=univ) (t:=I),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have fee : (n:ℝ) + ∑ j ∈ I, ∑ i,tiny Y i j^4 ≤ (5+2*M)*I.card*n := by
    linarith only [b,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α:=ℝ) n)]
  refine (mul_le_mul_of_nonneg_left fee (by positivity : 0 ≤ ((L+1)*I.card*mu n p)^3)).trans ?_
  unfold eps at ord
  linarith only [mul_le_mul_of_nonneg_right ord
    (show 0 ≤ (L+1)^3*(5+2*M)*I.card by positivity)]

end HD44.Six.MarkLF
