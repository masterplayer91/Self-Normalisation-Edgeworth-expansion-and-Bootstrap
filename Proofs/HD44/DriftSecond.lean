import HD44.TiltScalar
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

theorem clip_sq (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M) (j : Fin p) :
    (∫ v,(ampRow n j v)^2 ∂(P:Measure (Vec p))) ≤ 1 := by
  have c := integral_mono ((row_bd n j).sq.int (P:Measure (Vec p)))
    (var_integrable mom j) (by
      intro v
      change |core (HD44.Six.cutoff n p) (v j)|^2 ≤ _
      rw [sq_abs];unfold core;split
      · simpa using sq_nonneg (v j)
      exact le_rfl)
  exact c.trans_eq (by simpa only [sq,correl] using (std j).2)

theorem drift_sum (loc : Location n p q T) (ss : |s|=1)
    (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (j : Fin p) (i k : Fin n) (z : Vec p × Vec p) :
    (∑ l, ∫ v, drift q s j i k z l v^2 ∂(P:Measure (Vec p))) ≤
      (T+2*T^2)*Dsize n p := by
  let f := drift q s j i k z
  have h (l : Fin n) : (∫ v,f l v ^2 ∂(P:Measure (Vec p))) ≤
      (q^2/n) + (if l=i then T^2 else 0) + (if l=k then T^2 else 0) := by
    by_cases e : l=k ∨ l=i
    · have b := drift_bd loc ss j i k z l
      have a : BD (f l) := ⟨b.1,T,zero_le_one.trans loc.Ap,b.2⟩
      have r := integral_mono (a.sq.int (P:Measure (Vec p))) (integrable_const (T^2))
        (fun v => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (b.2 v) 2)
      rw [integral_const,measureReal_univ_eq_one,one_smul] at r
      apply r.trans
      rcases e with h|h <;> rw [if_pos h] <;> split <;>
        linarith only [sq_nonneg T,show 0 ≤ q^2/n by positivity]
    have u : ∀ v,f l v ^ 2 = q^2/n * (ampRow n j v)^2 := by
      intro v
      simp only [f,drift,plug,if_neg (not_or.mp e).1,if_neg (not_or.mp e).2,kept,amp,ampRow,
        clip,mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),sq_abs,show s^2=1 by rw [←sq_abs,ss,one_pow],
        one_mul]
    simp only [u,integral_const_mul,if_neg (not_or.mp e).2,if_neg (not_or.mp e).1,add_zero]
    exact mul_le_of_le_one_right (by positivity) (clip_sq std mom j)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have r := sum_le_sum (s:=univ) (fun l _ => h l)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ np.ne',Finset.sum_ite_eq',mem_univ,if_true] at r
  exact r.trans (by linarith only [loc.up,mul_le_mul_of_nonneg_left (size_lb (n:=n) (p:=p)) (sq_nonneg T)])

theorem scale_second (loc : Location n p q T) :
    Dsize n p ^2 * mu n p ^ 2 ≤ 1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have r := loc.small
  rw [goalRate,div_le_iff₀ (by positivity),one_mul] at r
  have u : Dsize n p^3 ≤ n := by nlinarith
  apply le_of_mul_le_mul_left _ np
  linarith only [u,congrArg (fun y => Dsize n p^2 * y) (mu_sq (n:=n) (p:=p))]

end Osc
end HD44.Six
