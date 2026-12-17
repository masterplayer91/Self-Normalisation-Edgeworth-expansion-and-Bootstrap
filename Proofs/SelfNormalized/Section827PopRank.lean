import SelfNormalized.Section827PopObserved
import SelfNormalized.Section826TailMatrix
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open SelfNormalized.Specification (correl)
open SelfNormalized.CubeDensityChart

def center (d:Rows n p):RankPlane p:=(0,-(point d).2)
def badScatter (P:RowLaw p) (n:ℕ) (D:ℝ):Set (Rows n p):=
  {x|¬ ‖scatterEntry (normalizedRows x)-correl P‖≤D/3}

theorem point_scatter [NeZero p] (x:Rows n p) (j k:Fin p):
    (point x).2 (quadraticSlot j k)=scatterEntry (normalizedRows x) j k:=by
  simp only [point,raw_quadraticSlot,normalized_entry]

theorem self_rank [NeZero p] (x d:Rows n p) (tp:0<t) (tu:t<1):
    rawRank x≤t ↔ point x+center d∈movingCube d t:=by
  have e:=rawRank_le_iff_movingCube x (fun _=>1) tp tu
  rw [show weighted x (fun _=>1)=x by funext i j;exact one_mul _] at e
  have eq:planeScatter d (point x+center d)=planeScatter x (observedPlane x (fun _=>1)):=by
    ext j k
    rw [observed_scatter,show weighted (normalizedRows x) (fun _=>1)=normalizedRows x by funext i j;exact one_mul _]
    simp only [planeScatter,Matrix.of_apply,Prod.snd_add,Pi.add_apply,center,Pi.neg_apply,
      point_scatter]
    unfold scatterEntry;ring
  have num:planeNumerator (point x+center d)=planeNumerator (observedPlane x (fun _=>1)):=by
    funext j
    simp [planeNumerator,point,center,observedPlane]
  rw [e]
  simp only [movingCube,Set.mem_setOf_eq,num,eq]

theorem shift_inside [NeZero p] {x d:Rows n p} {D:ℝ} (dp:0<D)
    (hd:d∉badScatter P n D) (hx:x∉badScatter P n D) (i j:Fin p):
    |(point x+center d).2 (quadraticSlot i j)|<D:=by
  have d1:‖scatterEntry (normalizedRows d)-correl P‖≤D/3:=not_not.mp hd
  have x1:‖scatterEntry (normalizedRows x)-correl P‖≤D/3:=not_not.mp hx
  have e:‖scatterEntry (normalizedRows x)-scatterEntry (normalizedRows d)‖≤D/3+D/3:=
    (norm_sub_le_norm_sub_add_norm_sub _ (correl P) _).trans (add_le_add x1
      (by rw [norm_sub_rev]; exact d1))
  have s:=norm_le_pi_norm (scatterEntry (normalizedRows x)-scatterEntry (normalizedRows d)) i
  have z:=(norm_le_pi_norm _ j).trans (s.trans e)
  simp only [Real.norm_eq_abs,Pi.sub_apply,sub_eq_add_neg] at z
  simp only [Prod.snd_add,Pi.add_apply,center,Pi.neg_apply,point_scatter]
  exact z.trans_lt (by linarith)

#print axioms self_rank
#print axioms shift_inside
end SelfNormalized.TwoRunBounds.Pop
end
