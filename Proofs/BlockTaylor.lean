import BlockWeight
/-! Endpoint Taylor restoration for a compensated block of r rows.
The normalization by the combinatorial weight is inside the test.
Only second powers per row are charged before Taylor expansion. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Block
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

def polyValue (s : ℕ) (c : ℕ → Rows r p → ℝ) (h : ℝ) (x : Rows r p) :=
  ∑ k ∈ range s, h^k * c k x

structure Local (s : ℕ) (K h : ℝ) (G : Rows r p → ℝ) (c : ℕ → Rows r p → ℝ) : Prop where
  test : Measurable G
  coeff : ∀ k < s, Measurable (c k)
  lower : ∀ k < s, ∀ x, |c k x| ≤ K * weight x ^ 2 * weight x ^ k
  large : ∀ x, 1 < h*weight x → |G x| ≤ K * weight x ^ 2
  small : ∀ x, h*weight x ≤ 1 →
    |G x - polyValue s c h x| ≤ K * weight x ^ 2 * (h*weight x)^s

theorem restore {a h : ℝ} (hn : 0 < h) (kn : 0 ≤ K)
    (a0 : 0 ≤ a) (lo : (s:ℝ)-1 ≤ a) (hi : a ≤ (s:ℝ))
    {G : Rows r p → ℝ} {c : ℕ → Rows r p → ℝ} (st : Local s K h G c) (x : Rows r p) :
    |G x - polyValue s c h x| ≤ ((1+(s:ℝ))*K*h^a)*weight x^(2+a) := by
  have wp := weight_pos x
  let T := K * weight x ^ 2 * (h * weight x)^a
  have tn : 0 ≤ T := by unfold T; positivity
  have eq : ((1+(s:ℝ))*K*h^a)*weight x^(2+a) = T + s*T := by
    unfold T
    rw [rpow_add wp,mul_rpow hn.le wp.le,rpow_two]
    ring
  rw [eq]
  rcases le_or_gt (h*weight x) 1 with h1|h1
  · apply (st.small x h1).trans
    apply le_trans (b:=T) _ (le_add_of_nonneg_right (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge (by positivity) h1 hi
  apply (abs_sub ..).trans
  apply add_le_add
  · exact (st.large x h1).trans (le_mul_of_one_le_right (by positivity) (one_le_rpow h1.le a0))
  unfold polyValue
  apply (abs_sum_le_sum_abs _ _).trans
  have each (k : ℕ) (hk : k ∈ range s) : |h^k * c k x| ≤ T := by
    have ks := mem_range.mp hk
    have le : (k:ℝ)+1 ≤ s := by exact_mod_cast (show k+1 ≤ s from ks)
    rw [abs_mul,abs_of_nonneg (pow_nonneg hn.le _)]
    apply (mul_le_mul_of_nonneg_left (st.lower k ks x) (pow_nonneg hn.le _)).trans
    rw [mul_left_comm,← mul_pow,← rpow_natCast (h*weight x) k]
    unfold T
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1.le (show (k:ℝ) ≤ a by linarith)) (by positivity)
  exact (sum_le_sum each).trans_eq (by simp)

theorem local_integral {h a : ℝ} (hn : 0 < h) (kn : 0 ≤ K)
    (a0 : 0 ≤ a) (lo : (s:ℝ)-1 ≤ a) (hi : a ≤ (s:ℝ))
    (P : RowLaw p) (mom : momentBound P (2+a) M)
    {G : Rows r p → ℝ} {c : ℕ → Rows r p → ℝ} (st : Local s K h G c) :
    |(∫ x, G x ∂rawSample P r) -
      ∑ k ∈ range s, h^k * (∫ x, c k x ∂rawSample P r)| ≤
      ((1+(s:ℝ))*K*h^a)*(1+p*M)^r := by
  let μ := rawSample P r
  have ci (k : ℕ) (hk : k ∈ range s) : Integrable (c k) μ := by
    have ks := mem_range.mp hk
    refine (integrate_weight P mom (by positivity) (c k) (st.coeff k ks) kn ?_).1
    intro x
    have le : (k:ℝ)+1 ≤ s := by exact_mod_cast (show k+1 ≤ s from ks)
    apply (st.lower k ks x).trans
    rw [rpow_add (weight_pos x),rpow_two,mul_assoc,← rpow_natCast (weight x) k]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (weight_ge x) (by linarith))
        (sq_nonneg _)) kn
  have ii (k : ℕ) (hk : k ∈ range s) : Integrable (fun x => h^k * c k x) μ :=
    (ci k hk).const_mul _
  let L := polyValue s c h
  have li : Integrable L μ := integrable_finset_sum _ ii
  have lm : Measurable L := Finset.measurable_sum _ fun k hk =>
    measurable_const.mul (st.coeff k (mem_range.mp hk))
  obtain ⟨ri,rb⟩ := integrate_weight P mom (by positivity) (fun x => G x - L x) (st.test.sub lm)
    (by positivity : 0 ≤ (1+(s:ℝ))*K*h^a) (restore hn kn a0 lo hi st)
  have gi : Integrable G μ := by
    simpa only [Pi.add_def,sub_add_cancel] using ri.add li
  rw [integral_sub gi li] at rb
  dsimp only [L,polyValue] at rb
  rw [integral_finset_sum _ ii] at rb
  simp only [integral_const_mul] at rb
  exact rb

end SelfNormalized.FixedEndpoint.Block
#print axioms SelfNormalized.FixedEndpoint.Block.local_integral
