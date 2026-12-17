import DilationAssembly
/-! Product weights for simultaneous row replacements. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Block
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

def weight (x : Rows r p) : ℝ := ∏ i, size (x i)

theorem weight_ge (x : Rows r p) : 1 ≤ weight x := by
  have h := prod_le_prod (s:=univ) (f:=fun _ : Fin r => (1:ℝ)) (g:=fun i => size (x i))
    (fun _ _ => zero_le_one) (fun _ _ => le_max_left ..)
  simpa [weight] using h

theorem weight_pos (x : Rows r p) : 0 < weight x := zero_lt_one.trans_le (weight_ge x)

theorem weight_moment (r : ℕ) (P : RowLaw p) (mom : momentBound P q M) (qn : 0 ≤ q) :
    Integrable (fun x => weight x ^ q) (rawSample P r) ∧
    (∫ x, weight x ^ q ∂rawSample P r) ≤ (1+p*M)^r := by
  let μ := (P : Measure (Vec p))
  let g := fun x : Vec p => 1 + ∑ j, |x j|^q
  let v := fun x : Vec p => size x ^ q
  have gd : Integrable g μ :=
    (integrable_const _).add (integrable_finset_sum _ fun j _ => (mom j).1)
  have mg : (∫ x, g x ∂μ) ≤ 1+p*M := by
    dsimp [g]
    rw [integral_add (integrable_const _) (integrable_finset_sum _ fun j _ => (mom j).1),
      integral_const, integral_finset_sum _ (fun j _ => (mom j).1)]
    simp only [measureReal_univ_eq_one, smul_eq_mul, one_mul]
    exact add_le_add_left ((sum_le_sum (fun j _ => (mom j).2)).trans_eq (by simp)) _
  have vn (x : Vec p) : 0 ≤ v x := rpow_nonneg (size_pos x).le _
  have vi : Integrable v μ := by
    apply gd.mono' (show Measurable v by unfold v size; fun_prop).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (vn x)]
    exact size_power x qn
  have mb : (∫ x, v x ∂μ) ≤ 1+p*M := (integral_mono vi gd (fun x => size_power x qn)).trans mg
  let ms : (k : Fin r) → MeasureSpace (Vec p) := fun _ => ⟨μ⟩
  let f := fun _ : Fin r => v
  have eq : (fun x : Rows r p => weight x ^ q) = fun x => ∏ i, f i (x i) := by
    funext x
    exact (Real.finset_prod_rpow univ (fun i => size (x i)) (fun i _ => (size_pos _).le) q).symm
  rw [eq]
  constructor
  · exact @Integrable.fintype_prod_dep ℝ _ (Fin r) _ (fun _ => Vec p) f ms
      (fun _ => inferInstanceAs (SigmaFinite μ)) (fun _ => vi)
  · apply (@integral_fintype_prod_eq_prod ℝ _ (Fin r) _ (fun _ => Vec p) f ms
      (fun _ => inferInstanceAs (SigmaFinite μ))).trans_le
    change (∏ _ : Fin r, ∫ x, v x ∂μ) ≤ _
    rw [prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_nonneg vn) mb r

theorem integrate_weight (P : RowLaw p) (mom : momentBound P q M) (qn : 0 ≤ q)
    (f : Rows r p → ℝ) (mf : Measurable f) (kn : 0 ≤ K)
    (point : ∀ x, |f x| ≤ K * weight x ^ q) :
    Integrable f (rawSample P r) ∧ |∫ x, f x ∂rawSample P r| ≤ K * (1+p*M)^r := by
  obtain ⟨hi,hb⟩ := weight_moment r P mom qn
  have ig := hi.const_mul K
  have a : ∀ x, ‖f x‖ ≤ K * weight x ^ q := by simpa [Real.norm_eq_abs] using point
  have fi := ig.mono' mf.aestronglyMeasurable (ae_of_all _ a)
  refine ⟨fi,?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono fi.norm ig a).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb kn

end SelfNormalized.FixedEndpoint.Block
#print axioms SelfNormalized.FixedEndpoint.Block.integrate_weight
