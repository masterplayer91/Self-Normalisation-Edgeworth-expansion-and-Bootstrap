import SelfNormalized.Section836Restore
open MeasureTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S : Finset ι}
variable {w f g : Finset ι → ℝ} {d : ι → ℝ}

theorem partial_exact (w : Finset ι → ℝ) (S : Finset ι) (m : ℕ) :
    partialSum (joint w) S m = avoid w S + (-1:ℝ)^m*remMass w S m := by
  induction m with
  | zero => simp [partialSum,rem_init]
  | succ m ih =>
    have q : partialSum (joint w) S (m+1) =
        partialSum (joint w) S m + (-1:ℝ)^(m+1)*layer (joint w) S (m+1) :=
      sum_range_succ _ _
    rw [q,ih,←rem_add,pow_succ]
    ring

theorem gaussian_layer (wn : ∀ J,0 ≤ w J) (mp : 1 ≤ m) :
    |partialSum (joint w) S m - avoid w S| ≤ (1/2:ℝ)^m*generating w 2 := by
  rw [partial_exact,add_sub_cancel_left,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (rem_nn wn _ _)]
  have a : remMass w S m ≤ layer (joint w) S m := by
    cases m with
    | zero => omega
    | succ n => rw [←rem_add];exact le_add_of_nonneg_right (rem_nn wn _ _)
  simpa [cover] using a.trans (show layer (joint w) S m ≤ (1/2:ℝ)^m*generating w (2*1) by
    simpa [layer,cover] using layer_cover wn (show (0:ℝ)≤1 by norm_num) S m)

omit [DecidableEq ι] [Fintype ι] in
theorem partial_add (f g : Finset ι → ℝ) (S : Finset ι) (m : ℕ) :
    partialSum (fun J => f J + g J) S m = partialSum f S m + partialSum g S m := by
  simp only [partialSum,layer,sum_add_distrib,mul_add]

theorem restore_schedule {u : ℕ → ℝ} (un : ∀ k, 0 ≤ u k) (dn : ∀ j, 0 ≤ d j)
    (wn : ∀ J, 0 ≤ w J) (hm : Monotone u) (one : 1 ≤ u 1)
    (failed : ∀ j,j ∉ S → 1 < u 1*d j)
    (major : ∀ J,J.card ≤ m → |f J| ≤ (1+∑ j ∈ J,d j)*w J) :
    |partialSum f S m - partialSum f univ m| ≤ 2*(∑ j, coeff u w j*d j) := by
  have two (J) : 0 ≤ 2*w J := mul_nonneg (by norm_num) (wn J)
  refine (restore un dn two (fun J le b => missing_bill dn (wn J) failed hm b (major J le) one)).trans_eq ?_
  rw [←sum_toll,←sum_toll,mul_sum]
  exact sum_congr rfl fun J _ => by unfold toll;ring

#print axioms restore_schedule
end OrdinaryWildThreeHalves.Calibration.Endpoints
