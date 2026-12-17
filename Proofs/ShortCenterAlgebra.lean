import ShortCenterWalk

/-! Algebra of admissible linear centering terms on a block. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

def Mild (f : Rows r p → ℝ) : Prop :=
  Measurable f ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |f x| ≤ L * weight x ^ 2

def Centered (f : Rows (r+1) p → ℝ) : Prop :=
  ∃ a : Correction p r, (∀ i l, Mild (a i l)) ∧ ∀ x, adjust a x = f x

theorem Mild.zero : Mild (fun _ : Rows r p => (0:ℝ)) :=
  ⟨measurable_const,0,le_rfl,by simp⟩

theorem Mild.add {f g : Rows r p → ℝ} (hf : Mild f) (hg : Mild g) :
    Mild (fun x => f x + g x) := by
  obtain ⟨mf,A,ha,af⟩ := hf
  obtain ⟨mg,B,hb,bg⟩ := hg
  refine ⟨mf.add mg,A+B,add_nonneg ha hb,fun x => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (af x) (bg x))

theorem Mild.mul {f : Rows r p → ℝ} (hf : Mild f) (c : ℝ) :
    Mild (fun x => c*f x) := by
  obtain ⟨mf,A,ha,af⟩ := hf
  refine ⟨measurable_const.mul mf,|c| * A,by positivity,fun x => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (af x) (abs_nonneg c)

theorem Centered.zero : Centered (fun _ : Rows (r+1) p => (0:ℝ)) :=
  ⟨fun _ _ _ => 0,fun _ _ => Mild.zero,by simp [adjust]⟩

theorem Centered.add {f g : Rows (r+1) p → ℝ} (hf : Centered f) (hg : Centered g) :
    Centered (fun x => f x + g x) := by
  obtain ⟨a,ha,af⟩ := hf
  obtain ⟨b,hb,bg⟩ := hg
  refine ⟨fun i l y => a i l y + b i l y,fun i l => (ha i l).add (hb i l),fun x => ?_⟩
  dsimp only
  rw [← af x,← bg x]
  simp [adjust,mul_add,sum_add_distrib]

theorem Centered.mul {f : Rows (r+1) p → ℝ} (hf : Centered f) (c : ℝ) :
    Centered (fun x => c*f x) := by
  obtain ⟨a,ha,af⟩ := hf
  refine ⟨fun i l y => c*a i l y,fun i l => (ha i l).mul c,fun x => ?_⟩
  dsimp only
  rw [← af x]
  simp only [adjust,mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro l _
  ring

theorem Centered.sub {f g : Rows (r+1) p → ℝ} (hf : Centered f) (hg : Centered g) :
    Centered (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem Centered.sum {ι : Type*} (S : Finset ι) (f : ι → Rows (r+1) p → ℝ)
    (hf : ∀ i ∈ S, Centered (f i)) : Centered (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Centered.zero
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem Centered.single (i : Fin (r+1)) (l : Fin p) {f : Rows r p → ℝ} (hf : Mild f) :
    Centered (fun x : Rows (r+1) p => x i l * f (fun j => x (i.succAbove j))) := by
  let a : Correction p r := fun j k => if j=i then if k=l then f else fun _ => 0 else fun _ => 0
  refine ⟨a,?_,?_⟩
  · intro j k; dsimp [a]; split_ifs <;> first | exact hf | exact Mild.zero
  intro x
  simp [adjust,a,ite_apply,mul_ite]

def zeroAt (i : Fin (r+1)) (y : Rows r p) : Rows (r+1) p :=
  i.insertNth (α:=fun _ => Vec p) 0 y

theorem zeroAt_measurable (i : Fin (r+1)) : Measurable (zeroAt (p:=p) i) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => Vec p) i).symm
  exact e.measurable.comp (show Measurable (fun y : Rows r p => ((0:Vec p),y)) by fun_prop)

theorem zeroAt_weight (i : Fin (r+1)) (y : Rows r p) : weight (zeroAt i y) = weight y := by
  rw [weight,Fin.prod_univ_succAbove _ i]
  have e : size (zeroAt i y i) = 1 := by simp [zeroAt,size]
  rw [e,one_mul]
  apply prod_congr rfl; intro j _
  rw [zeroAt,Fin.insertNth_apply_succAbove]

theorem Centered.linear (i : Fin (r+1)) (l : Fin p) {f : Rows (r+1) p → ℝ}
    (mf : Measurable f) (bf : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |f x| ≤ K * weight x)
    (finv : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    Centered (fun x => x i l * f x) := by
  let g : Rows r p → ℝ := f ∘ zeroAt i
  obtain ⟨K,k0,kb⟩ := bf
  have mg : Mild g := by
    refine ⟨mf.comp (zeroAt_measurable i),K,k0,fun y => ?_⟩
    have h := kb (zeroAt i y)
    rw [zeroAt_weight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith [weight_ge y]) k0)
  have eq : (fun x => x i l * f x) =
      fun x : Rows (r+1) p => x i l * g (fun j => x (i.succAbove j)) := by
    funext x
    apply congrArg (x i l * ·)
    apply finv
    intro j hj
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    rw [zeroAt,Fin.insertNth_apply_succAbove]
  rw [eq]
  exact Centered.single i l mg

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.Centered.linear
