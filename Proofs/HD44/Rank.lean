import HD44.Gaussian
import HD44.Tail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

def safe (x : Rows n p) := ∀ j, columnNorm x j ≠ 0
def sameOutside (S : Finset (Fin p)) (x y : Rows n p) :=
  ∀ j, j ∉ S → ∀ i, x i j = y i j
def quiet (S : Finset (Fin p)) (s : ℝ) (x : Rows n p) :=
  ∀ j ∈ S, |component x j| ≤ s

theorem cube_mono (x : Rows n p) (hx : safe x) (h : s ≤ t) :
    cubeRank x s ≤ cubeRank x t := by
  unfold cubeRank
  simp only [if_neg (not_exists.mpr hx)]
  exact measureReal_mono (μ:=stdPi (Fin n)) (fun z hz j => le_trans (hz j) h)

theorem cube_change {x y : Rows n p} (hx : safe x) (hy : safe y)
    {S : Finset (Fin p)} (e : sameOutside S x y) (h : s ≤ t) :
    cubeRank x t ≤ cubeRank y t + S.card * gaussTail s := by
  have b : (stdPi (Fin n)).real (⋃ j ∈ S,{z | s < |linCol y j z|}) ≤ S.card * gaussTail s := by
    refine (measureReal_biUnion_finset_le S _).trans_eq ?_
    simp_rw [fun j => tail_one y j (hy j) s,sum_const,nsmul_eq_mul]
  unfold cubeRank
  simp only [if_neg (not_exists.mpr hx),if_neg (not_exists.mpr hy)]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl b))
  intro z hz
  apply or_iff_not_imp_right.mpr
  intro ne j
  change |linCol y j z| ≤ t
  by_cases js : j ∈ S
  · refine le_trans (le_of_not_gt ?_) h
    exact fun w => ne (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨js,w⟩⟩)
  have id : linCol y j z = linCol x j z := by
    simp only [linCol,columnNorm,←e j js]
  rw [id]; exact hz j

variable [NeZero p]

theorem max_compare {x y : Rows n p} {S : Finset (Fin p)}
    (e : sameOutside S x y) (q : quiet S s x) (h : s < maximum .absolute x) :
    maximum .absolute x ≤ maximum .absolute y := by
  have z : maximum .absolute x ≤ max s (maximum .absolute y) := by
    apply Finset.sup'_le
    intro j hj
    by_cases js : j ∈ S
    · exact le_max_of_le_left (q j js)
    apply le_max_of_le_right
    have id : component x j = component y j := by simp only [component,columnNorm,e j js]
    rw [id]
    exact Finset.le_sup' (fun j => coordScore .absolute (component y j)) hj
  exact (le_max_iff.mp z).resolve_left (not_le_of_gt h)

theorem rank_move {x y : Rows n p} (hx : safe x) (hy : safe y)
    {S : Finset (Fin p)} (e : sameOutside S x y) (q : quiet S s x)
    (low : cubeRank x s ≤ t) (bound : S.card * gaussTail s ≤ b) (hb : 0 ≤ b)
    (h : rawRank y ≤ t) : rawRank x ≤ t+b := by
  rcases le_or_gt (maximum .absolute x) s with z|z
  · exact (cube_mono x hx z).trans (low.trans (le_add_of_nonneg_right hb))
  exact (cube_change hx hy e z.le).trans
    (add_le_add ((cube_mono y hy (max_compare e q z)).trans h) bound)

def trim (x : Rows n p) : Rows n p := fun i j => core (cutoff n p) (x i j)
def changed (x : Rows n p) := univ.filter (fun j => 0 < number (cutoff n p) j x)
theorem changed_count (x : Rows n p) :
    ((changed x).card:ℝ) ≤ ∑ j,number (cutoff n p) j x := by
  have h (j) (hj : j ∈ changed x) : 1 ≤ number (cutoff n p) j x := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < marked (cutoff n p) j (x i) := by
      by_contra! no
      exact (not_le_of_gt (mem_filter.mp hj).2) (sum_nonpos fun i _ => no i)
    have e := single_le_sum (f:=fun i => marked (cutoff n p) j (x i))
      (fun i _ => mark_nn _ _) (mem_univ i)
    dsimp only at e
    rw [(mark_bit _ _).resolve_left hi.ne'] at e
    exact e
  have z := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one] at z
  exact z.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => num_nn _ _))

theorem trim_same (x : Rows n p) : sameOutside (changed x) x (trim x) := by
  intro j hj i
  have z : number (cutoff n p) j x ≤ 0 := by simpa [changed] using hj
  have q : ¬cutoff n p < |x i j| := by
    intro h
    have m := single_le_sum (f:=fun i => marked (cutoff n p) j (x i))
      (fun i _ => mark_nn _ _) (mem_univ i)
    dsimp only at m
    rw [show marked (cutoff n p) j (x i) = 1 from if_pos h] at m
    exact not_lt_of_ge z (zero_lt_one.trans_le m)
  simp [trim,core,q]

theorem weighted_same (x : Rows n p) (w : Fin n → ℝ) :
    sameOutside (changed x) (weighted x w) (weighted (trim x) w) :=
  fun j hj i => congrArg (fun t => w i*t) (trim_same x j hj i)

end HD44.Six
