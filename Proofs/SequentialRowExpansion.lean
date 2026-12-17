import RowKernels
open MeasureTheory Function Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
variable (P G:Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure G]

def defect (f:Test E):Test E := difference (step P f) (step G f)

def mixed (n m:ℕ)(f:Test E):Test E:=(step P)^[m] ((step G)^[n-m] f)

theorem mixed_difference (n m:ℕ)(f g:Test E):
    mixed P G n m (difference f g)=difference (mixed P G n m f) (mixed P G n m g):=by
  unfold mixed
  rw [(show Semiconj₂ (step G) difference difference from step_difference G).iterate (n-m)]
  exact (show Semiconj₂ (step P) difference difference from step_difference P).iterate m _ _

theorem diffs_mixed (n k m:ℕ)(within:m+k≤n)(f:Test E)(x:E):
    diffs (fun i=>(mixed P G n i f).value x) k m =
     (mixed P G (n-k) m ((defect P G)^[k] f)).value x :=by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [diff_shift,ih (m+1) (by omega), ih m (by omega)]
    let b:=(defect P G)^[k] f
    let i:=n-(k+1)-m
    have n0:(n-k)-(m+1)=i:=by dsimp [i];omega
    have n1:(n-k)-m=i+1:=by dsimp [i];omega
    have comm:Function.Commute (step P) (step G):=step_comm P G
    have d:Semiconj₂ (step G) difference difference:=step_difference G
    have d':Semiconj₂ (step P) difference difference:=step_difference P
    change ((step P)^[m+1] ((step G)^[(n-k)-(m+1)] b)).value x -
      ((step P)^[m] ((step G)^[(n-k)-m] b)).value x =
      ((step P)^[m] ((step G)^[i] ((defect P G)^[k+1] f))).value x
    rw [n0,n1,iterate_succ_apply,iterate_succ_apply,
      (comm.iterate_right i) b, Function.iterate_succ_apply' (defect P G) k]
    change _ = ((step P)^[m] ((step G)^[i] (difference (step P b) (step G b)))).value x
    rw [d.iterate i, d'.iterate m]
    rfl

/-- A finite, nonasymptotic row-replacement bound for genuine probability laws and every
bounded Borel test. The hypotheses on the finite differences explicitly involve the
two original row kernels and only n−k remaining independent rows. -/
theorem row_replacement_bound (n k:ℕ)(kn:k≤n)(f:Test E)(x:E) {ε:ℝ}(ep:0≤ε)
    (remainder:∀m,m+k≤n → |(mixed P G (n-k) m ((defect P G)^[k] f)).value x|≤ε):
    |((step P)^[n] f).value x-
      ∑j ∈ range k,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] f)).value x|
    ≤(n.choose k:ℝ)*ε :=by
  let a:=fun m=>(mixed P G n m f).value x
  have bound:=taylor_bound n k a ep (fun m hm=>by simpa only [a,diffs_mixed P G n k m hm] using remainder m hm)
  have endpt:a n=((step P)^[n] f).value x:=by simp [a,mixed]
  rw [endpt] at bound
  refine le_trans (le_of_eq ?_) bound
  congr 2
  unfold jet
  apply sum_congr rfl
  intro j hj
  have jn:0+j≤n:=by have jk:=mem_range.mp hj;omega
  rw [show diffs a j 0=(mixed P G (n-j) 0 ((defect P G)^[j] f)).value x from diffs_mixed P G n j 0 jn f x]
  simp [mixed]

end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.row_replacement_bound
