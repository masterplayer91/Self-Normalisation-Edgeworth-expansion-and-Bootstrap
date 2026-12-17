import HD44.Core
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable {H : ℝ}

def regular (P : RowLaw p) (H v L b : ℝ) (x : Rows n p) :=
  (∀ j,L * number H j x ≤ b) ∧
  (∀ j,v^2 * (∑ i,(core H (x i j))^4) ≤ b) ∧
  (∀ j k,v * |(∑ i,core H (x i j)*core H (x i k))-n*correl P j k| ≤ b)

theorem tail_count (mom : Sixth (P:Measure (Vec p)) M) (hp : 0 < H)
    (lp : 0 < L) (j : Fin p) (t : ℝ) :
    (sample P n).real {x | n*(exp L * (M/H^6)) + t ≤ L*number H j x} ≤ exp (-t) := by
  have g : (∫ y, exp (L*marked H j y) ∂(P:Measure (Vec p))) ≤ exp (exp L * (M/H^6)) := by
    have e : (fun y => exp (L * marked H j y)) = fun y => 1+(exp L-1)*marked H j y := by
      funext y; rcases mark_bit (b:=H) j y with f|f <;> simp [f]
    rw [e,integral_add (integrable_const _) ((mark_int P j).const_mul _),
      integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,add_comm]
    refine le_trans (add_le_add ?_ le_rfl) (add_one_le_exp _)
    exact mul_le_mul (sub_le_self _ zero_le_one) (rare mom hp j)
      (integral_nonneg (mark_nn j)) (exp_nonneg _)
  have hi (y) : L*marked H j y ≤ L := mul_le_of_le_one_right lp.le (mark_le _ _)
  simpa only [number,←mul_sum] using sample_tail (n:=n) P
    (measurable_const.mul (mark_meas j)) hi g t

theorem tail_four (mom : Sixth (P:Measure (Vec p)) M) (vp : 0 < v)
    (vh : v*H^2=1) (j : Fin p) (t : ℝ) :
    (sample P n).real {x | n*(2*v^2*(1+M)) + t ≤ v^2*(∑ i, core H (x i j)^4)} ≤ exp (-t) := by
  have im : Measurable (fun y : Vec p => v^2*core H (y j)^4) :=
    measurable_const.mul (((core_meas H).comp (measurable_pi_apply j)).pow_const _)
  simpa only [←mul_sum] using sample_tail (n:=n) P im (fun y => four_small vp vh _)
    (four_mgf mom vp vh j) t

def pairBad (P : RowLaw p) (H s b : ℝ) (j k : Fin p) :=
  {x : Rows n p | b ≤ s*((∑ i,core H (x i j)*core H (x i k))-n*correl P j k)}

theorem tail_pair (mom : Sixth (P:Measure (Vec p)) M) (vp : 0 < v)
    (vh : v*H^2=1) (hp : 0 < H) (sv : |s| = v) (j k : Fin p) (t : ℝ) :
    (sample P n).real (pairBad (n:=n) P H s (n*(2*v^2*(1+M)) + t) j k) ≤ exp (-t) := by
  refine (measureReal_mono ?_).trans (sample_tail P (pair_meas j k) (pair_cap vp vh sv j k)
    (pair_mgf mom vp vh hp sv j k) t)
  intro x hx
  simp only [pairBad,Set.mem_setOf_eq,pair,←mul_sum] at hx ⊢
  linarith

theorem design (mom : Sixth (P:Measure (Vec p)) M) (vp : 0 < v) (hp : 0 < H)
    (vh : v*H^2=1) (lp : 0 < L) (t : ℝ)
    (count : n*(exp L * (M/H^6)) + t ≤ b)
    (regularity : n*(2*v^2*(1+M)) + t ≤ b) :
    (sample P n).real {x | ¬ regular P H v L b x} ≤
      (2*p + 2*(p:ℝ)^2)*exp (-t) := by
  let C := ⋃ j, {x : Rows n p | n*(exp L * (M/H^6)) + t ≤ L*number H j x}
  let D := ⋃ j, {x : Rows n p | n*(2*v^2*(1+M)) + t ≤ v^2*(∑ i, core H (x i j)^4)}
  let A := fun s => ⋃ j,⋃ k, pairBad (n:=n) P H s (n*(2*v^2*(1+M)) + t) j k
  have c : (sample P n).real C ≤ p*exp (-t) := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun j _ =>
      tail_count mom hp lp j t)).trans_eq (by simp))
  have d : (sample P n).real D ≤ p*exp (-t) := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun j _ =>
      tail_four mom vp vh j t)).trans_eq (by simp))
  have e (s) (sv : |s|=v) : (sample P n).real (A s) ≤ p*(p*exp (-t)) := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun j _ =>
      (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun k _ =>
      tail_pair mom vp vh hp sv j k t).trans_eq (by simp : (∑ _k : Fin p, exp (-t)) =
        p*exp (-t))))).trans_eq (by simp))
  refine (measureReal_mono ?_).trans ((measureReal_union_le (C ∪ D) (A v ∪ A (-v))).trans
    ((add_le_add ((measureReal_union_le C D).trans (add_le_add c d))
     ((measureReal_union_le _ _).trans (add_le_add (e v (abs_of_pos vp))
       (e (-v) (by rw [abs_neg,abs_of_pos vp]))))).trans_eq (by ring)))
  intro x hx
  by_contra h
  apply hx
  simp only [Set.mem_union,not_or] at h
  refine ⟨fun j => (le_of_not_ge (fun z => h.1.1 (Set.mem_iUnion.mpr ⟨j,z⟩))).trans count,
          fun j => (le_of_not_ge (fun z => h.1.2 (Set.mem_iUnion.mpr ⟨j,z⟩))).trans regularity,?_⟩
  intro j k
  have f := fun s (ne : x ∉ A s) => show x ∉ pairBad P H s (n*(2*v^2*(1+M)) + t) j k from
    fun z => ne (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨k,z⟩⟩)
  have i := f v h.2.1
  have l := f (-v) h.2.2
  simp only [pairBad,Set.mem_setOf_eq,not_le] at i l
  rw [←abs_of_pos vp,←abs_mul,abs_le]
  constructor <;> linarith

end HD44.Six
