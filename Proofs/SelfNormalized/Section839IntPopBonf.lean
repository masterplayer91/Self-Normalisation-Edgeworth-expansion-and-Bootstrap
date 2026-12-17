import SelfNormalized.Section839IntPopLevel
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

variable {z e R w : ℝ} {m:ℕ}

/-- A Bonferroni bound for an arbitrary law of retained exceedance sets.
The last-layer estimate is needed only at order m. -/
theorem moved_bonferroni (X G:Finset (Fin p)→ℝ) (xn:∀J,0≤X J)
    (mp:1≤m) (zn:0≤z) (en:0≤e) (small:(1/2:ℝ)^m≤R)
    (center: |gaussianMaxCDF F s + partialSum G univ m - a| ≤ w)
    (err:∀J:Finset (Fin p), J.card≤m →
      |joint X J - (upperIntersection F J s + G J)| ≤ e*cover (padded F s) z J)
    (last:∀J:Finset (Fin p), J.card=m →
      joint X J ≤ 2*upperIntersection F J s + e*cover (padded F s) z J) :
    |avoid X univ - a| ≤ 3*R*generating (gaussianAtoms F s) 2 +
      2*e*generating (padded F s) z + w := by
  let A:=gaussianAtoms F s
  let H:=padded F s
  let g:=fun J=>upperIntersection F J s + G J
  have ga : 0≤generating A 2 := by
    rw [←cover_sum]; exact sum_nonneg fun J _=>cover_nn (atoms_pos F s) (by norm_num) J
  have gg := mul_le_mul_of_nonneg_right small ga
  have hh := mul_le_mul_of_nonneg_left (levels_cover (padded_nn F s) zn univ m) en
  have lev : layer (joint A) univ m ≤ (1/2:ℝ)^m * generating A 2 := by
    simpa [layer,cover] using layer_cover (atoms_pos F s) (show (0:ℝ)≤1 by norm_num) univ m
  have lv : layer (cover H z) univ m ≤ generating H z := by
    rw [←cover_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun J _ _ => cover_nn (padded_nn F s) zn J
  have d1 : |avoid X univ - partialSum (joint X) univ m| ≤
      2*(R*generating A 2)+e*generating H z := by
    rw [abs_sub_comm,partial_exact,add_sub_cancel_left,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (rem_nn xn _ _)]
    have cut:remMass X univ m ≤ layer (joint X) univ m := by
      cases m with
      | zero => omega
      | succ j => rw [←rem_add];exact le_add_of_nonneg_right (rem_nn xn _ _)
    refine cut.trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (lev.trans gg) (by norm_num))
      (mul_le_mul_of_nonneg_left lv en)))
    unfold layer
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum;intro J hj
    unfold A
    rw [atoms_are_intersections]
    exact last J (mem_powersetCard.mp hj).2
  have d2 : |partialSum (joint X) univ m - partialSum g univ m| ≤
      e*generating H z := by
    refine (signed_distance (w:=fun J=>e*cover H z J) (fun J _ j =>err J j)).trans ?_
    simpa only [H,layer,mul_sum] using hh
  have d3 := (signed_center mp center).trans (add_le_add gg le_rfl)
  change |partialSum g univ m - a| ≤ R*generating A 2+w at d3
  refine (abs_sub_le _ (partialSum (joint X) univ m) _).trans ?_
  have d4 := (abs_sub_le (partialSum (joint X) univ m) (partialSum g univ m) a).trans (add_le_add d2 d3)
  exact (add_le_add d1 d4).trans_eq (by unfold A H;ring)

#print axioms moved_bonferroni
end OrdinaryWildThreeHalves.Calibration.Endpoints
