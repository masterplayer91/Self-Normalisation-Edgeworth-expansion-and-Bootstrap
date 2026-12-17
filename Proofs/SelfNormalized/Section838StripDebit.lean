import SelfNormalized.Section838StripDelete
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 860000
open Set

/-- A large row is paid for by the marginal fourth moment *times* a
leave-one-out tail, even though the event uses the full sample. -/
theorem debit_one (law : dataClass P M κ U) (j : Fin p) (i : Fin n)
    (hp : 0 < H) (tn : 0 ≤ s) :
    (Base.sample P n).real {x | H < |x i j| ∧ s ≤ component x j} ≤
      M/H^4 * residualTail P (fun x => x j) {i} (s^2-1) := by
  let f := fun x : Vec p => if H < |x j| then (1:ℝ) else 0
  have fm : Measurable f := Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply j).abs) measurable_const measurable_const
  have fn (x) : 0 ≤ f x := by unfold f; split_ifs <;> norm_num
  have fb (x) : f x ≤ 1 := by unfold f; split_ifs <;> norm_num
  have fi := int_bdd (P:Measure (Vec p)) fm (V:=1) (fun x => by rw [abs_of_nonneg (fn x)];exact fb x)
  have price : (∫x,f x ∂(P:Measure (Vec p))) ≤ M/H^4 := by
    have pt (x : Vec p) : f x ≤ (x j)^4 / H^4 := by
      apply (le_div_iff₀ (by positivity)).mpr
      by_cases h : H < |x j|
      · simp only [f,if_pos h,one_mul]
        have b := pow_le_pow_left₀ hp.le h.le 4
        rwa [←abs_pow,abs_of_nonneg (show 0 ≤ (x j)^4 by positivity)] at b
      · simp only [f,if_neg h,zero_mul];positivity
    have c := integral_mono fi ((law.1 j).2.2.1.div_const _) pt
    rw [integral_div] at c
    exact c.trans (div_le_div_of_nonneg_right (law.1 j).2.2.2 (by positivity))
  have mark := joint_witness_exceedance P (fun x => x j) (measurable_pi_apply j) {i}
     (fun _ => f) (s^2) (fun _ => fm) (fun _ => fn) (fun _ => fb)
  simp only [Finset.prod_singleton,Finset.card_singleton,Nat.cast_one] at mark
  let E := {x : Rows n p | H < |x i j| ∧ s^2 ≤ (component x j)^2}
  have em : MeasurableSet E := by
    have m1 : Measurable (fun x : Rows n p => |x i j|) := by fun_prop
    have m2 : Measurable (fun x : Rows n p => (component x j)^2) := by unfold component columnNorm; fun_prop
    exact (measurableSet_lt measurable_const m1).inter (measurableSet_le measurable_const m2)
  have eq : (fun x : Rows n p => f (x i)*(if s^2 ≤ (partialSN univ (fun k => x k j))^2
       then (1:ℝ) else 0)) = E.indicator (fun _ => (1:ℝ)) := by
    funext x
    change f (x i)*(if s^2 ≤ (component x j)^2 then (1:ℝ) else 0) = _
    by_cases h : H < |x i j| <;> by_cases g : s^2 ≤ (component x j)^2 <;>
      simp [f,E,Set.indicator,h,g]
  rw [eq,integral_indicator em,setIntegral_const,smul_eq_mul,mul_one] at mark
  have sub : {x : Rows n p | H < |x i j| ∧ s ≤ component x j} ⊆ E :=
    fun _ hx => ⟨hx.1,pow_le_pow_left₀ tn hx.2 2⟩
  exact (measureReal_mono sub).trans (mark.trans (mul_le_mul_of_nonneg_right price measureReal_nonneg))

def tailSum (P : ProbabilityMeasure (Vec p)) (n : ℕ) (s : ℝ) :=
  ∑ j : Fin p,∑ i : Fin n,residualTail P (fun x => x j) {i} ((s-margin p s)^2-1)

theorem debit [NeZero n] [NeZero p] (law : dataClass P M κ U)
    (ms : margin p s ≤ s) (rp : 0 < r) :
    (Base.sample P n).real (large_entry n p r s) ≤
      M/(r*√n/√(logSize n p))^4 * tailSum P n s := by
  let h := r*√n/√(logSize n p)
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : 0 < h := by unfold h; positivity
  let E := fun (j : Fin p) (i : Fin n) => {x : Rows n p |
    h < |x i j| ∧ s-margin p s ≤ component x j}
  have sub : large_entry n p r s ⊆ ⋃ j, ⋃ i,E j i := by
    rintro x ⟨j,hj,i,hi⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,hi,hj⟩⟩
  apply (measureReal_mono sub).trans
  apply (measureReal_iUnion_fintype_le _).trans
  unfold tailSum
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  exact (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun i _ =>
    debit_one law j i hp (sub_nonneg.mpr ms))

#print axioms debit
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
