import Wild45.SignedDraw
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

namespace Design

theorem fixed_abs (s t : ℝ) (tp : 0 < t) (p : Design) (ν : ProbabilityMeasure ℝ) :
    (sample ν p.n).real {w | maximum .absolute (draw s p w).X ≤ t} =
      (sample ν p.n).real {w | (1:ℝ)*score s p w ≤ t} +
      (sample ν p.n).real {w | (-1:ℝ)*score s p w ≤ t} - 1 := by
  let A := {w | (1:ℝ)*score s p w ≤ t}
  let B := {w | (-1:ℝ)*score s p w ≤ t}
  have mb : MeasurableSet B := measurableSet_le
    (measurable_const.mul (score_meas s p)) measurable_const
  have un : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall;intro w
    change 1*score s p w ≤ t ∨ -1*score s p w ≤ t;by_contra! h;linarith
  have eq : {w | maximum .absolute (draw s p w).X ≤ t} = A ∩ B := by
    ext w
    simp only [A,B,Set.mem_inter_iff,Set.mem_setOf_eq,score,scalar,coordScore,abs_le,
      one_mul,neg_mul,neg_le];exact and_comm
  have k := measureReal_union_add_inter (μ:=sample ν p.n) (s:=A) mb
  rw [un,show (sample ν p.n).real Set.univ = 1 by simp] at k
  rw [eq,←k];ring

def valid (T : Target) (t : ℝ) := T = .absolute → 0 < t
theorem valid_near {T : Target} (ht : valid T t) : ∀ᶠ y in 𝓝 t, valid T y := by
  cases T with
  | upper => exact Eventually.of_forall fun _ h => by contradiction
  | absolute =>
    filter_upwards [lt_mem_nhds (ht rfl)] with y hy
    exact fun _ => hy

theorem fixed (T : Target) (m : Weight ν) (s u : ℝ) (ht : valid T t) :
    Tendsto (fun p => (sample ν p.n).real {w | maximum T (draw s p w).X ≤ t})
      (near u) (𝓝 (F T (s*u) t)) := by
  have a := signed_draw m s u t (σ:=1) (by norm_num)
  cases T with
  | upper => simpa only [F,tag,zero_mul,add_zero,one_mul,score] using a
  | absolute =>
    have b := signed_draw m s u t (σ:= -1) (by norm_num)
    simp_rw [fixed_abs s t (ht rfl)]
    simpa only [F,tag,one_mul,neg_mul,sub_neg_eq_add,←add_sub_assoc] using (a.add b).sub_const 1
end Design

end Wild45
