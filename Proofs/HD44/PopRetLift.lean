import HD44.PopRetWeighted
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

theorem single_inj : Function.Injective (single (p:=p)) := by
  intro j k h
  by_contra hj
  have e := congrFun h j
  simp [single,hj] at e

theorem one_mass {j : Fin p} (ss : |s j| = 1)
    (ma : mass n α ≤ H / √(Dsize n p)) :
    mass n (combine n j (s j) α) ≤ (1+H)/√(Dsize n p) := by
  have bp := cut_pos (n:=n) (p:=p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dx := size_lb (n:=n) (p:=p)
  have h : |s j/√(n:ℝ)| * cutoff n p ≤ 1/√(Dsize n p) := by
    rw [abs_div,ss,abs_of_pos (sqrt_pos.mpr np),HD44.Six.cutoff]
    calc
      _ = 1/Dsize n p := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le
        (sqrt_pos.mpr (zero_lt_one.trans_le dx)) (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have v (e : Index p) :
      |combine n j (s j) α e| * cutoff n p ^deg e ≤
        (if e=single j then |s j/√(n:ℝ)| * cutoff n p else 0)+|α e| * cutoff n p ^deg e := by
    by_cases u : e=single j
    · subst e
      simp only [combine,if_true,degree_single,pow_one,←add_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) bp.le
    simp [combine,u]
  unfold mass at *
  refine (sum_le_sum (s:=liftIndices p 4) (fun e _ => v e)).trans ?_
  rw [sum_add_distrib,Finset.sum_ite_eq',if_pos (belongs j),add_div]
  exact add_le_add h ma

def coeff (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ) (s z : Vec p) :=
  weighted z (fun j => combine n j (s j) (gradA n (F j) (V j)))

theorem energy (norm : ∀ j, (F j).Normalized n P A) (base : ∀ j i,|V j i| ≤ B)
    (ss : ∀ j, |s j| = 1) (un : ∑ j,z j^2 = 1) : signal n (coeff n F V s z) := by
  have ev (j : Fin p) : coeff n F V s z (single j) = z j * (s j/√(n:ℝ)) := by
    unfold coeff weighted
    rw [sum_eq_single j]
    · simp [combine,(grad_bound (norm j) (base j)).1 j]
    · intro i _ ne
      simp [combine,(grad_bound (norm i) (base i)).1 j,show single j ≠ single i from fun h => ne (single_inj h).symm]
    · simp
  have sub : univ.image single ⊆ liftIndices p 4 := by
    intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact belongs _
  unfold signal
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  rw [sum_image single_inj.injOn]
  have h (j : Fin p) : coeff n F V s z (single j)^2 = z j^2/n := by
    rw [ev,mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),←sq_abs (s j),ss,one_pow,
      ←mul_div_assoc,mul_one]
  simp only [h,←Finset.sum_div,un,le_refl]

theorem total_mass (norm : ∀ j, (F j).Normalized n P A) (base : ∀ j i,|V j i| ≤ B)
    (ss : ∀ j, |s j| = 1) (hz : On z I) (un : ∑ j,z j^2 = 1)
    (size : (I.card:ℝ) ≤ Dsize n p) :
    mass n (coeff n F V s z) ≤ 1+3*A^2*B^2 := by
  have xp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have h := (l1 hz un).trans (sqrt_le_sqrt size)
  refine (weighted_mass z _ (fun j => one_mass (ss j) (grad_bound (norm j) (base j)).2)).trans ?_
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (mul_div_cancel₀ _ xp.ne')

/-- The normalized signed numerator and the linearization of the actual cubic
faces in each row, before adding the deterministic recentering constant. -/
def rowPhase (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (s z : Vec p) (t : ℝ) (x : Vec p) :=
  t * ∑ j,z j*((s j/√(n:ℝ))*clip n x j - ∑ i,gradW n (F j) (V j) i * (F j).row n i x)

theorem exact_phase (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (s z : Vec p) (t : ℝ) : rowPhase n F V s z t = testPhase n (coeff n F V s z) t := by
  funext x
  simp only [rowPhase,testPhase,coeff,weighted_eval,poly_combined,gradA,Cubic.row]

end Osc.Retain
end HD44.Six
