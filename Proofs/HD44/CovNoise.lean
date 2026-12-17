import HD44.Noise
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

open Wild45 (Weight)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {j k' : Fin p}

def rowcoef (x : Rows n p) (s : ℝ) (j k : Fin p) :=
  fun i => pair (Hcore n p) s j k (x i)
def boundNoise (n p : ℕ) (M B : ℝ) :=
  (coreBound n p M + 2*Dsize n p)*(1+B^2)
def calm (x : Rows n p) (M B : ℝ) (w : Fin n → ℝ) :=
  ∀ j k, |fluctuations (rowcoef x (mu n p) j k) w| ≤ boundNoise n p M B

theorem per_pair (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (g : design P M x) (sv : |s|=mu n p) (j k : Fin p) :
    (sample ν n).real {w | boundNoise n p M B ≤ fluctuations (rowcoef x s j k) w}
    ≤ exp (-(2*Dsize n p)) := by
  refine noise_tail wt bp bn (a:=coreBound n p M) ?_ ?_ _
  · intro i
    rw [rowcoef,pair,abs_mul,sv]
    exact prod_scale mu_pos core_id _ _
  have q := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    show rowcoef x s j k i ^2 ≤ mu n p ^2 *
      (core (Hcore n p) (x i j)^4 + core (Hcore n p) (x i k)^4)/2 from by
      rw [rowcoef,pair,mul_pow,←sq_abs s,sv]
      nlinarith only [mul_nonneg (sq_nonneg (mu n p))
        (sq_nonneg ((core (Hcore n p) (x i j))^2-(core (Hcore n p) (x i k))^2))]
  rw [←Finset.sum_div,←mul_sum,sum_add_distrib,mul_add] at q
  linarith only [q,g.2.1 j,g.2.1 k]

theorem calm_exception (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (g : design P M x) :
    (sample ν n).real {w | ¬calm x M B w} ≤ 4*goalRate n p := by
  let E := fun s => ⋃ j, ⋃ k, {w | boundNoise n p M B ≤ fluctuations (rowcoef x s j k) w}
  have q (s) (sv : |s|=mu n p) : (sample ν n).real (E s) ≤
      p*(p*exp (-(2*Dsize n p))) := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun j _ =>
      (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun k _ =>
      per_pair wt bp bn g sv j k).trans_eq (by simp : (∑ _k : Fin p, exp (-(2*Dsize n p))) =
        p*exp (-(2*Dsize n p)))))).trans_eq (by simp))
  have d : 0 < mu n p := mu_pos
  refine (measureReal_mono ?_).trans ((measureReal_union_le (E (mu n p)) (E (-mu n p))).trans
    ((add_le_add (q _ (abs_of_pos d)) (q _ (by rw [abs_neg,abs_of_pos d]))).trans
      (le_trans ?_ absorb_dimension)))
  · intro w hw
    by_contra hn
    apply hw
    intro j k
    have no (s) (h : w ∉ E s) : fluctuations (rowcoef x s j k) w < boundNoise n p M B :=
      lt_of_not_ge fun e => h (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨k,e⟩⟩)
    have eq : fluctuations (rowcoef x (-mu n p) j k) w =
         -fluctuations (rowcoef x (mu n p) j k) w := by
      simp only [fluctuations,rowcoef,pair,neg_mul,sum_neg_distrib]
    have f := no (-mu n p) fun z => hn (Or.inr z)
    rw [eq] at f
    exact abs_le.mpr ⟨by linarith,(no _ fun z => hn (Or.inl z)).le⟩
  · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (exp_nonneg (-(2*Dsize n p)))]

end Mill
end HD44.Six
