import HD44.XCPath
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


open Window Osc Osc.Cubic
theorem fourth_bias (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M) {e : Index p}
    (u : deg e = 4) :
    |(n:ℝ)*(∫ x,atom n e x ∂(P:Measure (Vec p)))| ≤ eps n p ^ 2 * (1+4*M) := by
  have h : 2 ≤ deg e := by omega
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have mp := mu_pos (n:=n) (p:=p)
  have v (x : Vec p) : |atom n e x| ≤ mu n p^4*(1+∑ j ∈ supp e,x j^6) := by
    rw [atom,abs_mul,abs_of_nonneg (pow_nonneg mp.le _)]
    exact mul_le_mul (by rw [u]) (monomial_six x n h u.le)
      (abs_nonneg _) (by positivity)
  have g := integral_mono (atom_int P n h u.le).abs
    (((integrable_const (1:ℝ)).add (integrable_finset_sum (supp e) (fun j _ =>
      mom.int6 j))).const_mul (mu n p^4)) v
  rw [integral_const_mul,integral_add' (integrable_const _) (integrable_finset_sum _ (fun j _ =>
    mom.int6 j)),integral_const,measureReal_univ_eq_one,one_smul,
    integral_finset_sum _ (fun j _ => mom.int6 j)] at g
  have b := sum_le_sum (s:=supp e) fun j _ => mom.mom6 j
  rw [sum_const,nsmul_eq_mul] at b
  have y := b.trans (mul_le_mul_of_nonneg_right
    (show ((supp e).card:ℝ) ≤ 4 by exact_mod_cast supp_le (membership h u.le)) mn)
  have k := (abs_integral_le_integral_abs (μ:=(P:Measure (Vec p))) (f:=atom n e)).trans
    (g.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl y) (by positivity)))
  refine (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n)).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (n:ℝ) * mu n p^4 * Dsize n p := le_mul_of_one_le_right (by positivity) size_lb
    _ = eps n p ^ 2 := by rw [←mu_sq,eps]; ring

theorem even_delta (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (s : Slot p) (ev : ¬ isThird s) :
    |Osc.Cubic.Observed.delta P n s| ≤ eps n p ^ 2 * (1+4*M) := by
  cases s with
  | cov j k =>
    refine (cov_delta mn mom j k).trans ?_
    rw [←rate_eq]
    exact mul_le_mul (pow_le_pow_of_le_one eps_pos.le (eps_le rs) (by decide))
      (by linarith) (by positivity) (sq_nonneg _)
  | third j k l => exact (ev trivial).elim
  | fourth j k l m =>
    obtain ⟨e,h,f⟩ := four_label j k l m
    rw [delta_eq (s:=.fourth j k l m) (e:=e) (by omega) h.le (c:=0) ?_,zero_add]
    · exact fourth_bias mn mom h
    intro y
    rw [zero_add,Slot.increment,v4]
    apply sum_congr rfl
    intro i _
    simp only [atom,h,f,Correction.z,clip,trim]
    ring

end HD44.Six.Counts.SparseRank.Pop
