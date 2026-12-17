import ShortCenterAlgebra
/-! Bounds tracking a single weight per switched row. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

theorem walk_measurable {J : Jet r p} (b : Bounded J) (h : ℝ) (I : List (Fin r))
    (D : List (Fin r × Fin p)) (S : Finset (Fin r)) :
    Measurable (fun x => walk J h x I D S) := by
  induction I generalizing D S with
  | nil => exact b.measurable D S
  | cons i I ih =>
    simp only [walk]
    exact ((ih D (insert i S)).sub (ih D S)).sub (measurable_const.mul
      (Finset.measurable_sum _ fun l _ =>
         ((measurable_pi_apply l).comp (measurable_pi_apply i)).mul (ih ((i,l)::D) S)))

theorem walk_congr {J : Jet r p} (b : Bounded J) (h : ℝ) (I : List (Fin r))
    (D : List (Fin r × Fin p)) (S : Finset (Fin r)) (x y : Rows r p)
    (eqI : ∀ i ∈ I, x i = y i) (eqS : ∀ i ∈ S, x i = y i) :
    walk J h x I D S = walk J h y I D S := by
  induction I generalizing D S with
  | nil => exact b.depends D S x y eqS
  | cons i I ih =>
    have eq := eqI i (List.mem_cons_self ..)
    have tail : ∀ j ∈ I, x j = y j := fun j hj => eqI j (List.mem_cons_of_mem i hj)
    have both : ∀ j ∈ insert i S, x j = y j := by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact eq
      · exact eqS j hj
    rw [walk,walk,ih D (insert i S) tail both,ih D S tail eqS,eq]
    simp_rw [fun l => ih ((i,l)::D) S tail eqS]

def mass (I : List (Fin r)) (x : Rows r p) := ∏ i ∈ I.toFinset, size (x i)

theorem mass_pos (I : List (Fin r)) (x : Rows r p) : 0 < mass I x :=
  prod_pos (fun i _ => size_pos (x i))

theorem mass_le (I : List (Fin r)) (x : Rows r p) : mass I x ≤ weight x := by
  unfold weight mass
  rw [← prod_mul_prod_compl I.toFinset]
  apply le_mul_of_one_le_right (prod_nonneg (fun i _ => (size_pos (x i)).le))
  have h := prod_le_prod (s:=I.toFinsetᶜ) (f:=fun _ : Fin r => (1:ℝ)) (g:=fun i => size (x i))
    (fun _ _ => zero_le_one) (fun _ _ => le_max_left ..)
  simpa using h

theorem walk_mass {J : Jet r p} (b : Bounded J) (h : ℝ) (I : List (Fin r))
    (nd : I.Nodup) (D : List (Fin r × Fin p)) (S : Finset (Fin r)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |walk J h x I D S| ≤ K * mass I x := by
  induction I generalizing D S with
  | nil =>
    obtain ⟨K,k0,kb⟩ := b.bound D S
    exact ⟨K,k0,fun x => by simpa only [walk,mass,List.toFinset_nil,prod_empty,mul_one] using kb x⟩
  | cons i I ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨A,an,ha⟩ := ih nd' D (insert i S)
    obtain ⟨B,bn,hb⟩ := ih nd' D S
    choose C cn hc using fun l => ih nd' ((i,l)::D) S
    have up : 0 ≤ ∑ l, C l := sum_nonneg (fun l _ => cn l)
    refine ⟨A+B+|h| * (∑ l, C l),by positivity,fun x => ?_⟩
    have mp := mass_pos I x
    have m : mass (i::I) x = size (x i) * mass I x := by
      rw [mass,List.toFinset_cons,prod_insert (by simpa using ni)]
      rfl
    have grow : mass I x ≤ mass (i::I) x := by
      rw [m]
      exact le_mul_of_one_le_left mp.le (le_max_left ..)
    rw [walk,add_mul,add_mul]
    apply (abs_sub ..).trans
    refine add_le_add ((abs_sub ..).trans (add_le_add ((ha x).trans
      (mul_le_mul_of_nonneg_left grow an)) ((hb x).trans (mul_le_mul_of_nonneg_left grow bn)))) ?_
    rw [abs_mul,mul_assoc,Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro l _
    have hx : |x i l| ≤ size (x i) := (norm_le_pi_norm (x i) l).trans (le_max_right ..)
    rw [abs_mul,m,mul_left_comm (C l)]
    exact mul_le_mul hx (hc l x) (abs_nonneg _) (size_pos (x i)).le

theorem walk_growth {J : Jet r p} (b : Bounded J) (h : ℝ) (I : List (Fin r))
    (nd : I.Nodup) (D : List (Fin r × Fin p)) (S : Finset (Fin r)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |walk J h x I D S| ≤ K * weight x := by
  obtain ⟨K,kn,kb⟩ := walk_mass b h I nd D S
  exact ⟨K,kn,fun x => (kb x).trans (mul_le_mul_of_nonneg_left (mass_le I x) kn)⟩

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.walk_growth
