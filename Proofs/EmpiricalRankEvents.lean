import FiniteEmpiricalQuantile
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace SelfNormalized.EmpiricalRankEvents
open Experiments EmpiricalCalibration FiniteEmpiricalQuantile

/-- Even when the finite calibration curve jumps just to the right of its inverse,
its protected inverse is exactly the clipped quantile, including the empty-set case. -/
theorem threshold_inf {l u z:ℝ}(lu:l≤u):
  let A:={v ∈ Icc l u | z<v}
  (if A.Nonempty then sInf A else u) = min u (max l z) := by
  classical
  intro A
  by_cases zu:z<u
  · have uu:u∈A:=⟨⟨lu,le_rfl⟩,zu⟩
    have ne:A.Nonempty:=⟨u,uu⟩
    have bd:BddBelow A:=⟨l,fun v h=>h.1.1⟩
    have mu:max l z≤u:=max_le lu zu.le
    rw [if_pos ne,min_eq_right mu]
    apply le_antisymm _ (le_csInf ne (fun v h=>max_le h.1.1 h.2.le))
    by_contra! a
    let t:=(sInf A+max l z)/2
    have t0:max l z<t:=by dsimp [t];linarith
    have t1:t<sInf A:=by dsimp [t];linarith
    have su:sInf A≤u:=csInf_le bd uu
    have ht:t∈A:=⟨⟨(le_max_left ..).trans t0.le,t1.le.trans su⟩,(le_max_right ..).trans_lt t0⟩
    exact (not_le_of_gt t1) (csInf_le bd ht)
  · have ne:¬A.Nonempty:= fun ⟨v,h⟩=>zu (h.2.trans_le h.1.2)
    rw [if_neg ne,min_eq_left ((not_lt.mp zu).trans (le_max_right ..))]

variable {n p:ℕ} [NeZero n] [NeZero p]
abbrev Labels (n:ℕ) := Fin n→Fin n

def rankQuantile (s:Target)(x:Rows n p)(a:ℝ):ℝ:=
  left (fun i:Labels n=>leftRank s (selected x i)) a

theorem calibrated_exact (s:Target)(x:Rows n p){a η:ℝ}
    (ep:0<η)(eu:η≤1)(ap:0<a)(au:a≤1):
    calibratedLevel empirical s x η a=min (1-η/2) (max (η/2) (rankQuantile s x a)):=by
  classical
  have eq: {b∈Icc (η/2) (1-η/2) | a≤outerCoverage empirical s x b}=
      {b∈Icc (η/2) (1-η/2) | rankQuantile s x a < b}:=by
    ext b
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro bI
    have b0:0<b:=by linarith [bI.1]
    have b1:b≤1:=by linarith [bI.2]
    rw [empirical_calibration_curve s x b0 b1]
    exact (left_lt_iff (fun i:Labels n=>leftRank s (selected x i)) b ap au).symm
  unfold calibratedLevel
  dsimp only
  rw [eq]
  exact threshold_inf (by linarith)

def nestedStrictRank (x:Rows n p):ℝ :=
  empirical x {y | empiricalRank y < empiricalRank x}

/-- The probability of the observed prepivot accepting is a strict outer-rank cdf.
The parent rank itself uses the inclusive empirical cdf. -/
theorem prepivot_exact (x:Rows n p){a:ℝ}(ap:0<a)(au:a≤1):
    prepivot x a ↔ nestedStrictRank x < a :=
  le_left_iff (fun i:Labels n=>empiricalRank (selected x i)) (empiricalRank x) ap au

def nestedInclusiveRank (s:Target)(x:Rows n p):ℝ :=
  empirical x {y|leftRank s y ≤ leftRank s x}

/-- At an observed strict rank inside the protection interval, calibration
amounts to an ordinary cdf of the inclusive outer rank of that strict rank. -/
theorem double_exact (s:Target)(x:Rows n p){a η:ℝ}
    (ep:0<η)(eu:η≤1)(ap:0<a)(au:a≤1):
    empiricalDouble s x η a ↔
      leftRank s x < 1-η/2 ∧ (leftRank s x < η/2 ∨ nestedInclusiveRank s x < a):=by
  rw [empirical_double_order s x ep eu a,calibrated_exact s x ep eu ap au,lt_min_iff,lt_max_iff]
  exact and_congr_right fun _=>or_congr_right (lt_left_iff (fun i:Labels n=>leftRank s (selected x i)) (leftRank s x) ap au)

end SelfNormalized.EmpiricalRankEvents
#print axioms SelfNormalized.EmpiricalRankEvents.double_exact
#print axioms SelfNormalized.EmpiricalRankEvents.prepivot_exact
