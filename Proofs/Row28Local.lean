import Row28Walk
import ShortTaylorCurve
import ShortGaussRegular
/-! Uniform, all-order short estimate from the product quadrature. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter RowCoefficient
open scoped BigOperators Topology Matrix ContDiff ENNReal
variable {p s r n : ℕ} {κ K M δ q : ℝ}

theorem zero_pos28 (x : Rows r p) (w : Choices r) :
    (0:ℝ) • pos28 univ.toList x w ∈ U := by
  simp [U]
  norm_num

def fixedCoeff28 (F : E r p → ℝ) :=
  avCoeff (quad univ.toList) (fun x w => curve28 F univ.toList x 0 w)

theorem local28 {C : ℝ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (cn : 0 ≤ C)
    (b : ∀ j ≤ 2*r+s, ∀ z ∈ U, ‖iteratedFDeriv ℝ j (H (r:=r) A B) z‖ ≤ C)
    (ss : 1 ≤ s) (hn : 2*r ≤ n) (np : 0 < n) :
    Local s (loss r s * (4^r*C)) (stepSize n) (normalized (J (H (r:=r) A B) n) n)
      (fixedCoeff28 (H A B)) := by
  have mg : Measurable (normalized (J (H (r:=r) A B) n) n) :=
    measurable_const.mul (walk_measurable (J_bounded hn np sm) _ _ _ _)
  have hp : 0 < stepSize n := by unfold stepSize; positivity
  refine local_avg (quad univ.toList) (fun x w => curve28 (H A B) univ.toList x 0 w)
    ss hp (by positivity) _ mg (fun k _ => curve28_meas_deriv sm _ k)
    (fun x w => line_smooth sm _ _ _ (zero_pos28 x w))
    (fun k hk x w => curve28_small sm cn b x w hk.le (zero_pos28 _ _)) ?_
    (normalized_small28 A B sm hn np) ?_ ?_ ?_
  · intro x _
    have large (w : Choices r) :
        |curve28 (H A B) univ.toList (clip n x) (delta28 n x) w (stepSize n)| ≤
        4^r*C*weight x ^ 2 := by
      apply curve28_large sm cn b x w np
      simpa [zclip] using path_mem hn np x ∅ univ.toList w (by simp)
    rw [normalized_eq28 A B sm hn np,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (pref_bound (by omega) np)).trans
    apply abs_integral_le_integral_abs.trans
    have f := compact_int (μ:=quad univ.toList) (cont_eval28 sm univ.toList hn np x)
    exact (integral_mono f.abs (integrable_const _) large).trans_eq (by simp)
  · intro x hx
    have c := cont_eval28 sm univ.toList hn np x
    rw [small_clip_eq np x hx,small_delta_eq np x hx] at c
    exact c.measurable
  · intro x hx w t ht
    exact line_smooth sm _ _ _ (small_mem hn np x hx _ w t ht)
  · intro x hx w k hk t ht
    exact curve28_small sm cn b x w hk (small_mem hn np x hx _ w t ht)

theorem const28 (p r s : ℕ) (kp : 0 < κ) (Kp : 0 < K) (ss : 1 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    spectralBounds P κ K → (∀ i j, (∑ l, A i l*A j l) = correl P i j) →
    ∀ B : Set (Vec p), MeasurableSet B →
    ContDiffOn ℝ ∞ (H (r:=r) A B) U ∧ ∀ n : ℕ, 2*r ≤ n → 0 < n →
    Local s C (stepSize n) (normalized (J (H (r:=r) A B) n) n) (fixedCoeff28 (H A B)) := by
  choose D dn hd using uniform r p kp Kp
  let R := ∑ j ∈ range (2*r+s+1), D j
  have rn : 0 ≤ R := sum_nonneg fun j _ => dn j
  have ln := (zero_le_one.trans (loss_ge r s))
  refine ⟨loss r s * (4^r*R),by positivity,?_⟩
  intro P A sp fac B mb
  have sm := (hd 0 P A sp fac B mb).1
  refine ⟨sm,fun n hn np => local28 A B sm rn ?_ ss hn np⟩
  intro j hj z hz
  exact ((hd j P A sp fac B mb).2 z hz).trans (single_le_sum (f:=D)
    (fun k _ => dn k) (mem_range.mpr (by omega)))

theorem mono28 {C D h : ℝ} {G : Rows r p → ℝ} {c : ℕ → Rows r p → ℝ}
    (le : C ≤ D) (hp : 0 ≤ h) (l : Local s C h G c) : Local s D h G c := by
  refine ⟨l.test,l.coeff,?_,?_,?_⟩
  · intro k hk x
    have w := weight_pos x
    exact (l.lower k hk x).trans (by gcongr)
  · intro x hx
    exact (l.large x hx).trans (by gcongr)
  · intro x hx
    have w := weight_pos x
    exact (l.small x hx).trans (by gcongr)

theorem pointwise (p s : ℕ) (ss : 1 ≤ s) (kp : 0 < κ) (Kp : 0 < K) :
    Block.Pointwise p s κ K := by
  choose C cn h using fun r => const28 p r s kp Kp ss
  refine ⟨∑ r ∈ range s, C r, sum_nonneg fun r _ => cn r, 2*s, ?_⟩
  intro P A sp fac B mb j hj
  obtain ⟨sm,hl⟩ := h (j+2) P A sp fac B mb
  refine ⟨fixedCoeff28 (H A B),?_⟩
  intro n hn
  have np : 0 < n := by omega
  have nr : 2*(j+2) ≤ n := by omega
  obtain ⟨a,ac,ae⟩ := gaussian_correction nr np A B sm
  refine ⟨a,ac,?_⟩
  rw [ae]
  exact mono28 (single_le_sum (f:=C) (fun r _ => cn r) (mem_range.mpr (by omega)))
    (by unfold stepSize; positivity) (hl n nr np)

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.pointwise
