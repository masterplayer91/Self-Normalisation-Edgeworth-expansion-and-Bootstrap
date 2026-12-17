import Wild42Support
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (bil)
-- Original definitions and block spectral theorem from OrdinaryWildThreeHalves.lean
def energy {k : ℕ} (v : Vec k) : ℝ := ∑ j, (v j)^2

/-- A is the fixed design after division by √n. -/
def project {n k : ℕ} (A : Rows n k) (v : Vec k) : Vec n :=
  fun i => ∑ j, A i j*v j
private def liftBlock {k p:ℕ} (J : Fin k ↪ Fin p) (v:Vec k) (j:Fin p) : ℝ :=
  ∑i, if J i=j then v i else 0

private theorem lift_at {k p:ℕ} (J : Fin k ↪ Fin p) (v:Vec k) (i:Fin k) : liftBlock J v (J i)=v i := by
  simp [liftBlock,J.injective.eq_iff]

private theorem sum_lift {k p:ℕ} (J : Fin k ↪ Fin p) (v:Vec k) (g:Fin p→ℝ→ℝ) (zero:∀j, g j 0=0) :
    (∑j,g j (liftBlock J v j))=∑i,g (J i) (v i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image J)) (fun j _ nj=>by
    have notj (i:Fin k) : J i≠j := fun e=> nj (mem_image.mpr ⟨i,mem_univ _,e⟩)
    simp [liftBlock,notj,zero])]
  rw [Finset.sum_image (fun x _ y _ e=>J.injective e)]
  simp only [lift_at]
/-- Every retained principal covariance block inherits *exactly* the two
spectral constants from the iid vector assumption. -/
theorem population_block_spectrum {k p:ℕ} (P:ProbabilityMeasure (Vec p))
    {M κ K:ℝ} (data:dataClass P M κ K) (J:Fin k ↪ Fin p) (v:Vec k) :
    κ*energy v ≤ bil (blockPopulation P J) v v ∧ bil (blockPopulation P J) v v ≤ K*energy v := by
  have a := data.2 (liftBlock J v)
  change κ*(∑j,(liftBlock J v j)^2) ≤ _ ∧ _≤ K*(∑j,(liftBlock J v j)^2) at a
  have eqE := sum_lift J v (fun _ r=>r^2) (by simp)
  have eqL (x:Vec p) := sum_lift J v (fun j r=>r*x j) (by simp)
  dsimp only at eqE eqL
  simp_rw [eqE,eqL] at a
  rw [block_population_form P data]
  exact a
def centeredDesign {n p k:ℕ} (J:Fin k→Fin p) (x:Rows n p):Rows n k:=
 fun i j=>(x i (J j)-(∑h,x h (J j))/n)/sqrt n
namespace EvenFit
variable {n k p : ℕ}
-- Definition used by Theorem43SingleEven.lean, lines 2403–2405.
def Geometry (A:Rows n k) (I:Finset (Fin n)) (B T lam:ℝ) :=
  (∀v,energy v≤T^2→∀i∈I,|project A v i| *(2*B)≤π ∧ (project A v i)^2≤1) ∧
  (∀v,lam*energy v≤∑i ∈ I,(project A v i)^2)
end EvenFit
#print axioms population_block_spectrum
end OrdinaryWildThreeHalves
