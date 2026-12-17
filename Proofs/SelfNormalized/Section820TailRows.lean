import SelfNormalized.Section820OneCent
import SelfNormalized.Section820TailGram
import SelfNormalized.Section820TailMills

/-! The two actual centering shifts and the bounded-design cutoff. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 1600000
variable {n p:ℕ} {M κ K U B:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

theorem spike_rows (x:Rows n p) (w v:Vec n) (j:Fin p):
    let a:=(∑i,x i j)/(n:ℝ)
    let t:=(∑i,resample x w i j)/(n:ℝ)
    column (resample (resample x w) v) j =
      partialSN univ (fun i=>v i*(w i*x i j-a*w i-t)) := by
  intro a t
  have e(i):resample (resample x w) v i j = v i*(w i*x i j-a*w i-t):=by
    change v i*(w i*(x i j-a)-t) = _
    ring
  simp only [column,partialSN,e]

theorem spike_gram [NeZero n] [NeZero p] (x:Rows n p) (w:Vec n) (j:Fin p)
    {a t c τ:ℝ} (kp:0<K)
    (h:c*n*(1+a^2+t^2) ≤ ∑i∈univ.filter (fun i=>|x i j|≤K), (w i*x i j-a*w i-t)^2)
    (sm:rate n p*K ≤ τ) :
    c*n*(1+a^2+t^2) ≤ ∑i∈cutoff x j τ, (w i*x i j-a*w i-t)^2 := by
  refine h.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>sq_nonneg _))
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact ((mul_le_mul_of_nonneg_left (mem_filter.mp hi).2
    (show 0≤√(logSize n p)/√(n:ℝ) by positivity)).trans
      (mul_le_mul_of_nonneg_right (scaled_rate (n:=n) (p:=p)).2 kp.le)).trans sm


end OrdinaryWildThreeHalves.EvenFit.One
end
