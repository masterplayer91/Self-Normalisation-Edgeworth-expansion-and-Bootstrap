import Row28Defs
import ShortCenterRow

/-! Geometry of the clipped short chart, including the interpolation
segment for every active row. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}
open RowCoefficient
open scoped ContDiff


theorem row_linear (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (i : Fin r) (vs : List (E r p))
    (off : ∀ v ∈ vs, (v i).1 = 0) (z : E r p) (hz : z ∈ U) (zi : (z i).1 = 0)
    (n : ℕ) (x : Rows r p) (np : 0 < n) :
    dir (v28 (Block.clip n x) i) (dirs (H A B) vs) z =
      (∑ j, x i j * dir (e i j) (dirs (H A B) vs) z) +
        stepSize n * dir (d28 (delta28 n x) i) (dirs (H A B) vs) z := by
  have hp : 0 < stepSize n := by unfold stepSize; positivity
  have eq : v28 (clip n x) i = v28 x i + stepSize n • d28 (delta28 n x) i := by
    funext j
    by_cases h : j = i
    · subst j
      apply Prod.ext
      · simp [v28,d28]
      · simp [v28,d28,delta28,smul_inv_smul₀ hp.ne']
    simp [v28,d28,Pi.single_apply,h]
  rw [eq,← dir_row A B sm i vs off z hz zi (x i)]
  unfold dir v28
  rw [map_add,map_smul,smul_eq_mul]

theorem row_size_le (x : Rows r p) (i : Fin r) : size (x i) ≤ weight x := by
  simpa [mass] using mass_le [i] x

theorem small_clip_eq (np : 0 < n) (x : Rows r p) (hx : stepSize n * weight x ≤ 1) :
    clip n x = x := by
  have le : weight x ≤ √(n:ℝ) := by
    rw [stepSize, inv_mul_le_iff₀ (by positivity : 0 < √(n:ℝ)), mul_one] at hx
    exact hx
  funext i j
  have h : |x i j| ≤ √(n:ℝ) :=
    (norm_le_pi_norm (x i) j).trans ((le_max_right ..).trans ((row_size_le x i).trans le))
  simp [clip,cutVec,EndpointVariance.truncate,h]

theorem small_delta_eq (np : 0 < n) (x : Rows r p) (hx : stepSize n * weight x ≤ 1) :
    delta28 n x = 0 := by
  funext i
  simp [delta28,small_clip_eq np x hx]

private def AtRow (n : ℕ) (x : Rows r p) (z : E r p) (i : Fin r) : Prop :=
  ∃ t ∈ Set.Icc 0 (stepSize n), z i = t • ((1:ℝ),clip n x i)

private theorem lam_step (w : Choices r) (i : Fin r) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (stepSize n)) : t * lam (w i) ∈ Set.Icc 0 (stepSize n) := by
  have h : lam (w i) ∈ Set.Icc (0:ℝ) 1 := by
    unfold lam
    split
    · exact (w i).2.property
    exact ⟨le_rfl,zero_le_one⟩
  exact ⟨mul_nonneg ht.1 h.1, (mul_le_of_le_one_right ht.1 h.2).trans ht.2⟩

private theorem in_U (hn : 2*r ≤ n) (np : 0 < n) (x : Rows r p) (z : E r p)
    (h : ∀ i, AtRow n x z i) : z ∈ U := by
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  have half : (∑ _ : Fin r, stepSize n ^ 2) ≤ (1:ℝ)/2 := by
    have le : 2*(r:ℝ) ≤ n := by exact_mod_cast hn
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      stepSize,inv_pow,sq_sqrt np'.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ np' (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  constructor
  · have sq : (∑ i, (z i).1^2) ≤ (1:ℝ)/2 := by
      apply le_trans _ half
      apply sum_le_sum; intro i _
      obtain ⟨t,ht,eq⟩ := h i
      rw [eq,Prod.smul_fst,smul_eq_mul,mul_one]
      exact pow_le_pow_left₀ ht.1 ht.2 _
    linarith
  · intro i j
    obtain ⟨t,ht,eq⟩ := h i
    have sp : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast np)
    have le : |clip n x i j| ≤ √(n:ℝ) :=
      (norm_le_pi_norm (clip n x i) j).trans ((le_max_right ..).trans (cut_size (x i) sp).1)
    rw [eq,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht.1]
    have hp : 0 < stepSize n := by unfold stepSize; positivity
    have m := mul_le_mul ht.2 le (abs_nonneg _) hp.le
    rw [stepSize,inv_mul_cancel₀ (by positivity : √(n:ℝ) ≠ 0)] at m
    linarith

private theorem at_path (n : ℕ) (x : Rows r p) (S : Finset (Fin r))
    (l : List (Fin r)) (w : Choices r) (dis : ∀ i ∈ l, i ∉ S) (i : Fin r) :
    AtRow n x (zclip n x S + stepSize n • pos28 l (clip n x) w) i := by
  have hp : 0 ≤ stepSize n := by unfold stepSize; positivity
  by_cases hi : i ∈ l
  · refine ⟨_,lam_step w i (Set.right_mem_Icc.mpr hp),?_⟩
    simp [zclip_apply,pos28,hi,dis i hi,smul_smul]
  by_cases hS : i ∈ S
  · refine ⟨stepSize n,Set.right_mem_Icc.mpr hp,?_⟩
    simp [zclip_apply,pos28,hi,hS,clip]
  refine ⟨0,Set.left_mem_Icc.mpr hp,?_⟩
  simp [zclip_apply,pos28,hi,hS]

theorem path_mem (hn : 2*r ≤ n) (np : 0 < n) (x : Rows r p) (S : Finset (Fin r))
    (l : List (Fin r)) (w : Choices r) (dis : ∀ i ∈ l, i ∉ S) :
    zclip n x S + stepSize n • pos28 l (Block.clip n x) w ∈ U :=
  in_U hn np x _ (at_path n x S l w dis)

theorem interval_mem (hn : 2*r ≤ n) (np : 0 < n) (x : Rows r p) (S : Finset (Fin r))
    (l : List (Fin r)) (w : Choices r) (dis : ∀ i ∈ l, i ∉ S)
    (i : Fin r) (ni : i ∉ l) (ns : i ∉ S) (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    (zclip n x S + stepSize n • pos28 l (Block.clip n x) w) +
      (a * stepSize n) • v28 (Block.clip n x) i ∈ U := by
  apply in_U hn np x
  intro j
  by_cases ji : j = i
  · subst j
    have hp : 0 ≤ stepSize n := by unfold stepSize; positivity
    refine ⟨a*stepSize n,⟨mul_nonneg ha.1 hp,mul_le_of_le_one_left hp ha.2⟩,?_⟩
    simp [zclip_apply,ns,ni,pos28,v28]
  obtain ⟨t,ht,eq⟩ := at_path n x S l w dis j
  refine ⟨t,ht,?_⟩
  rw [Pi.add_apply,eq]
  simp [v28,Pi.single_apply,ji]

theorem small_mem (hn : 2*r ≤ n) (np : 0 < n) (x : Rows r p)
    (hx : stepSize n * Block.weight x ≤ 1) (l : List (Fin r)) (w : Choices r)
    (t : ℝ) (ht : t ∈ Set.Icc 0 (stepSize n)) : t • pos28 l x w ∈ U := by
  apply in_U hn np x
  intro i
  by_cases hi : i ∈ l
  · refine ⟨_,lam_step w i ht,?_⟩
    simp [small_clip_eq np x hx,pos28,hi,smul_smul]
  refine ⟨0,Set.left_mem_Icc.mpr (ht.1.trans ht.2),?_⟩
  simp [pos28,hi]

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.row_linear
#print axioms SelfNormalized.FixedEndpoint.Short.path_mem
#print axioms SelfNormalized.FixedEndpoint.Short.interval_mem
#print axioms SelfNormalized.FixedEndpoint.Short.small_mem
