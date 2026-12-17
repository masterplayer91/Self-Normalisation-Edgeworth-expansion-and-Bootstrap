import HD44.GJetResponse
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


abbrev Tuple (p k : ℕ) := Fin k → Fin p
def v (i : Fin p) := fstDir (basis i)
def w (i : Fin p) := sndDir (basis i)
theorem v_sum (x : Vec p) : (∑ i,x i • v i) = fstDir x := by
  ext j <;> simp [v,fstDir,basis,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
theorem w_sum (x : Vec p) : (∑ i,x i • w i) = sndDir x := by
  ext j <;> simp [w,sndDir,basis,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
theorem two_sum (x : Vec p) (f : Fin p → Params p) :
    (∑ i,x i • (2:ℝ) • f i) = (2:ℝ) • ∑ i,x i • f i := by
  rw [smul_sum]
  exact sum_congr rfl fun i _ => smul_comm (x i) (2:ℝ) (f i)

def mon4 (x : Vec p) (t : Tuple p 4) := x (t 0) * x (t 1) * x (t 2) * x (t 3)
def mon6 (x y : Vec p) (t : Tuple p 6) :=
  (x (t 0)*x (t 1)*x (t 2)) * (y (t 3)*y (t 4)*y (t 5))

def coef4 (n : ℕ) (D : Rows m p) (q α : ℝ) (I : Finset (Fin p)) (t : Tuple p 4) :=
  jet [v (t 0), v (t 1), v (t 2), v (t 3)] (response n D q α I) 0 / 24

def coef22 (Y : Rows n p) (q α : ℝ) (I : Finset (Fin p)) (t : Tuple p 4) :=
  jet [v (t 0), v (t 1), w (t 2), w (t 3)] (liftDiag Y q α I) 0 / 8

def coef33 (n : ℕ) (D : Rows m p) (q α : ℝ) (I : Finset (Fin p)) (t : Tuple p 6) :=
  jet [v (t 0), v (t 1), (2:ℝ) • v (t 2), w (t 3), w (t 4), (2:ℝ) • w (t 5)]
    (response n D q α I) 0 / 144

theorem fourth_tensor (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (x : Vec p) :
    d4 n q α D x I = ∑ t,coef4 n D q α I t * mon4 x t := by
  have z := expand (response_smooth h hi) (fun _ : Fin 4 => x) (fun _ => v)
  simp only [List.ofFn_succ,List.ofFn_zero,v_sum] at z
  rw [fourth_response h hi,z,Finset.sum_div]
  apply sum_congr rfl
  intro t _
  simp [Fin.prod_univ_succ,coef4,mon4]
  ring

theorem diag_tensor (h : Central n Y q η T α) (hi : I.card ≤ order n p)
    (i : Fin n) :
    d22 Y q α i I = ∑ t,coef22 Y q α I t * mon4 (Y i) t := by
  have z := expand (h.diag_smooth hi) (fun _ : Fin 4 => Y i) ![v,v,w,w]
  simp [List.ofFn_succ,v_sum,w_sum] at z
  change jet [fstDir (Y i),fstDir (Y i),sndDir (Y i),sndDir (Y i)] _ _ / 8 = _
  rw [z,Finset.sum_div]
  apply sum_congr rfl
  intro t _
  simp [Fin.prod_univ_succ,coef22,mon4]
  ring

theorem paired_tensor (h : Central n D q η T α) (hi : I.card ≤ order n p)
    (x y : Vec p) :
    d33 n q α D x y I = ∑ t,coef33 n D q α I t * mon6 x y t := by
  have z := expand (response_smooth h hi) ![x,x,x,y,y,y]
    ![v,v,(fun i => (2:ℝ) • v i),w,w,(fun i => (2:ℝ) • w i)]
  simp [List.ofFn_succ,two_sum,v_sum,w_sum] at z
  rw [paired_response h hi]
  unfold pair3
  rw [List.cons_append,List.cons_append,List.cons_append,List.nil_append,z,Finset.sum_div]
  apply sum_congr rfl
  intro t _
  simp [Fin.prod_univ_succ,coef33,mon6]
  ring

end HD44.Six.Counts.SparseRank.Tilt.Jet
