import Row28Step
import ShortTaylor
/-! Exact representation of every order of the compensated short walk. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter RowCoefficient
open scoped BigOperators Topology Matrix ContDiff ENNReal
variable {p s r n : ℕ} {κ K M δ q : ℝ}

theorem integral_step28 (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (hn : 2*r ≤ n) (np : 0 < n)
    (x : Rows r p) (i : Fin r) (l : List (Fin r)) (D : List (Fin r × Fin p))
    (S : Finset (Fin r)) (ni : i ∉ l) (ns : i ∉ S) (dis : ∀ j ∈ l, j ∉ S) :
    stepSize n ^ 2 * (∫ w, obs28 (H A B) (i::l) n x D S w ∂quad (i::l)) =
    (∫ w, obs28 (H A B) l n x D (insert i S) w ∂quad l) -
    (∫ w, obs28 (H A B) l n x D S w ∂quad l) -
      stepSize n * ∑ j, x i j * ∫ w, obs28 (H A B) l n x ((i,j)::D) S w ∂quad l := by
  have cc := obs_cont28 sm (i::l) n x D S
    (fun w => path_mem hn np x S _ w (by simpa using And.intro ns dis))
  have di : ∀ j ∈ l, j ∉ insert i S := by
    intro j hj
    simp [show j ≠ i from fun h => ni (h ▸ hj),dis j hj]
  have c1 := obs_cont28 sm l n x D (insert i S) (fun w => path_mem hn np x _ _ w di)
  have c2 (d) := obs_cont28 sm l n x d S (fun w => path_mem hn np x _ _ w dis)
  have fi (j : Fin p) (_ : j ∈ univ) :
      Integrable (fun w => x i j * obs28 (H A B) l n x ((i,j)::D) S w) (quad l) :=
    (compact_int (c2 _)).const_mul _
  rw [quad_cons i l _ cc,← integral_const_mul]
  have eq (w) := obs_step28 A B sm hn np x i l D S ni ns dis w
  unfold mean28 at eq
  simp_rw [eq]
  have s1 : Integrable (fun w => obs28 (H A B) l n x D (insert i S) w -
      obs28 (H A B) l n x D S w) (quad l) := (compact_int c1).sub (compact_int (c2 D))
  rw [integral_sub s1
    ((integrable_finset_sum _ fi).const_mul _),
    integral_sub (compact_int c1) (compact_int (c2 D)),integral_const_mul,
    integral_finset_sum _ fi]
  simp_rw [integral_const_mul]

theorem walk_rep28 (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (hn : 2*r ≤ n) (np : 0 < n)
    (x : Rows r p) (l : List (Fin r)) (D : List (Fin r × Fin p))
    (S : Finset (Fin r)) (nd : l.Nodup) (dis : ∀ i ∈ l, i ∉ S) :
    walk (J (H A B) n) (stepSize n) x l D S =
      stepSize n ^ (2*l.length) * ∫ w, obs28 (H A B) l n x D S w ∂quad l := by
  induction l generalizing D S with
  | nil =>
    have zero (w : Choices r) : pos28 [] (clip n x) w = 0 := by funext i; simp [pos28]
    simp only [walk,J,obs28,vs28,List.flatMap_nil,List.nil_append,coeff28,List.map_nil,
      List.prod_nil,one_mul,zero,smul_zero,add_zero,integral_const,measureReal_univ_eq_one,
      one_smul,List.length_nil,mul_zero,pow_zero]
    rfl
  | cons i l ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    have ns := dis i (by simp)
    have dl := fun j (hj : j ∈ l) => dis j (List.mem_cons_of_mem i hj)
    have di : ∀ j ∈ l, j ∉ insert i S := by
      intro j hj
      simp [show j ≠ i from fun h => ni (h ▸ hj),dl j hj]
    rw [walk,ih D _ nd' di,ih D _ nd' dl,List.length_cons,Nat.mul_succ,pow_add,
      mul_assoc,integral_step28 A B sm hn np x i l D S ni ns dl]
    simp_rw [fun j => ih ((i,j)::D) S nd' dl]
    have um (j : Fin p) (a : ℝ) : x i j * (stepSize n ^ (2*l.length) * a) =
        stepSize n ^ (2*l.length) * (x i j * a) := by ring
    simp_rw [um]
    rw [← Finset.mul_sum]
    ring

theorem normalized_eq28 (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (hn : 2*r ≤ n) (np : 0 < n)
    (x : Rows r p) :
    normalized (J (H A B) n) n x = pref r (stepSize n) *
      ∫ w, curve28 (H A B) univ.toList (clip n x) (delta28 n x) w (stepSize n)
        ∂quad (univ : Finset (Fin r)).toList := by
  rw [normalized,walk_rep28 A B sm hn np x _ [] ∅ (nodup_toList _) (by simp),
    pref_step (by omega) np,length_toList,card_univ,Fintype.card_fin,← mul_assoc]
  simp [curve28,obs28,zclip,slotD]

theorem normalized_small28 (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (hn : 2*r ≤ n) (np : 0 < n)
    (x : Rows r p) (hx : stepSize n * weight x ≤ 1) :
    normalized (J (H A B) n) n x = pref r (stepSize n) *
      ∫ w, curve28 (H A B) univ.toList x 0 w (stepSize n)
        ∂quad (univ : Finset (Fin r)).toList := by
  rw [normalized_eq28 A B sm hn np x,small_clip_eq np x hx,small_delta_eq np x hx]

theorem cont_eval28 {F : E r p → ℝ} (sm : ContDiffOn ℝ ∞ F U)
    (l : List (Fin r)) (hn : 2*r ≤ n) (np : 0 < n) (x : Rows r p) :
    Continuous (fun w => curve28 F l (clip n x) (delta28 n x) w (stepSize n)) := by
  have c := obs_cont28 sm l n x [] ∅ (fun w => path_mem hn np x _ _ w (by simp))
  change Continuous (fun w => obs28 F l n x [] ∅ w) at c
  simpa [curve28,obs28,zclip,slotD] using c

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.normalized_eq28
