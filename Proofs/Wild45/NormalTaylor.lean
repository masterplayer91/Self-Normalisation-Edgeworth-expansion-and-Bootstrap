import Wild45.Peano
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}
theorem pdf_cont : Continuous pdf :=
  continuous_iff_continuousAt.mpr fun t => (pdf_derivative t).continuousAt
theorem phi_cont : Continuous Φ :=
  continuous_iff_continuousAt.mpr fun t => (cdf_derivative t).continuousAt

def D0 := Φ
def D1 := pdf
def D2 (t : ℝ) := -t*pdf t
def D3 (t : ℝ) := (t^2-1)*pdf t
def D4 (t : ℝ) := (-t^3+3*t)*pdf t
def D5 (t : ℝ) := (t^4-6*t^2+3)*pdf t
def D6 (t : ℝ) := (-t^5+10*t^3-15*t)*pdf t
theorem derivative0 (t : ℝ) : HasDerivAt D0 (D1 t) t := cdf_derivative t
theorem derivative1 (t : ℝ) : HasDerivAt D1 (D2 t) t := pdf_derivative t
theorem derivative2 (t : ℝ) : HasDerivAt D2 (D3 t) t := by
  unfold D2 D3
  convert ((hasDerivAt_id' t).neg).mul (pdf_derivative t) using 1 <;> simp <;> ring
theorem derivative3 (t : ℝ) : HasDerivAt D3 (D4 t) t := by
  unfold D3 D4
  convert (((hasDerivAt_id' t).pow 2).sub_const 1).mul (pdf_derivative t) using 1 <;> simp <;> ring
theorem derivative4 (t : ℝ) : HasDerivAt D4 (D5 t) t := by
  unfold D4 D5
  convert ((((hasDerivAt_id' t).pow 3).neg.add ((hasDerivAt_id' t).const_mul 3))).mul (pdf_derivative t) using 1 <;> simp <;> ring
theorem derivative5 (t : ℝ) : HasDerivAt D5 (D6 t) t := by
  unfold D5 D6
  convert (((((hasDerivAt_id' t).pow 4).sub (((hasDerivAt_id' t).pow 2).const_mul 6)).add_const 3)).mul (pdf_derivative t) using 1 <;> simp <;> ring

def rem6 (t x : ℝ) := D6 (t+x) - D6 t
theorem pea6 : Peano 0 rem6 := by
  have c := pdf_cont
  exact peano0 (f:=D6) (by unfold D6; fun_prop)

def rem5 (t x : ℝ) := D5 (t+x) - D5 t - D6 t*x^1/1
theorem pea5 : Peano 1 rem5 := by
  refine peano_step (fun t => by simp [rem5]) ?_ pea6
  intro t x
  convert (((derivative5 (t+x)).comp x ((hasDerivAt_id' x).const_add t)).sub_const (D5 t)).sub ((((hasDerivAt_id' x).pow 1).const_mul (D6 t)).div_const 1) using 1
  all_goals try rfl
  all_goals
    simp only [rem6,Function.comp_apply]
    ring

def rem4 (t x : ℝ) := D4 (t+x) - D4 t - D5 t*x^1/1 - D6 t*x^2/2
theorem pea4 : Peano 2 rem4 := by
  refine peano_step (fun t => by simp [rem4]) ?_ pea5
  intro t x
  convert ((((derivative4 (t+x)).comp x ((hasDerivAt_id' x).const_add t)).sub_const (D4 t)).sub ((((hasDerivAt_id' x).pow 1).const_mul (D5 t)).div_const 1)).sub ((((hasDerivAt_id' x).pow 2).const_mul (D6 t)).div_const 2) using 1
  all_goals try rfl
  all_goals
    simp only [rem5,Function.comp_apply]
    ring

def rem3 (t x : ℝ) := D3 (t+x) - D3 t - D4 t*x^1/1 - D5 t*x^2/2 - D6 t*x^3/6
theorem pea3 : Peano 3 rem3 := by
  refine peano_step (fun t => by simp [rem3]) ?_ pea4
  intro t x
  convert (((((derivative3 (t+x)).comp x ((hasDerivAt_id' x).const_add t)).sub_const (D3 t)).sub ((((hasDerivAt_id' x).pow 1).const_mul (D4 t)).div_const 1)).sub ((((hasDerivAt_id' x).pow 2).const_mul (D5 t)).div_const 2)).sub ((((hasDerivAt_id' x).pow 3).const_mul (D6 t)).div_const 6) using 1
  all_goals try rfl
  all_goals
    simp only [rem4,Function.comp_apply]
    ring

def rem2 (t x : ℝ) := D2 (t+x) - D2 t - D3 t*x^1/1 - D4 t*x^2/2 - D5 t*x^3/6 - D6 t*x^4/24
theorem pea2 : Peano 4 rem2 := by
  refine peano_step (fun t => by simp [rem2]) ?_ pea3
  intro t x
  convert ((((((derivative2 (t+x)).comp x ((hasDerivAt_id' x).const_add t)).sub_const (D2 t)).sub ((((hasDerivAt_id' x).pow 1).const_mul (D3 t)).div_const 1)).sub ((((hasDerivAt_id' x).pow 2).const_mul (D4 t)).div_const 2)).sub ((((hasDerivAt_id' x).pow 3).const_mul (D5 t)).div_const 6)).sub ((((hasDerivAt_id' x).pow 4).const_mul (D6 t)).div_const 24) using 1
  all_goals try rfl
  all_goals
    simp only [rem3,Function.comp_apply]
    ring

def rem1 (t x : ℝ) := D1 (t+x) - D1 t - D2 t*x^1/1 - D3 t*x^2/2 - D4 t*x^3/6 - D5 t*x^4/24 - D6 t*x^5/120
theorem pea1 : Peano 5 rem1 := by
  refine peano_step (fun t => by simp [rem1]) ?_ pea2
  intro t x
  convert (((((((derivative1 (t+x)).comp x ((hasDerivAt_id' x).const_add t)).sub_const (D1 t)).sub ((((hasDerivAt_id' x).pow 1).const_mul (D2 t)).div_const 1)).sub ((((hasDerivAt_id' x).pow 2).const_mul (D3 t)).div_const 2)).sub ((((hasDerivAt_id' x).pow 3).const_mul (D4 t)).div_const 6)).sub ((((hasDerivAt_id' x).pow 4).const_mul (D5 t)).div_const 24)).sub ((((hasDerivAt_id' x).pow 5).const_mul (D6 t)).div_const 120) using 1
  all_goals try rfl
  all_goals
    simp only [rem2,Function.comp_apply]
    ring

def rem0 (t x : ℝ) := D0 (t+x) - D0 t - D1 t*x^1/1 - D2 t*x^2/2 - D3 t*x^3/6 - D4 t*x^4/24 - D5 t*x^5/120 - D6 t*x^6/720
theorem pea0 : Peano 6 rem0 := by
  refine peano_step (fun t => by simp [rem0]) ?_ pea1
  intro t x
  convert ((((((((derivative0 (t+x)).comp x ((hasDerivAt_id' x).const_add t)).sub_const (D0 t)).sub ((((hasDerivAt_id' x).pow 1).const_mul (D1 t)).div_const 1)).sub ((((hasDerivAt_id' x).pow 2).const_mul (D2 t)).div_const 2)).sub ((((hasDerivAt_id' x).pow 3).const_mul (D3 t)).div_const 6)).sub ((((hasDerivAt_id' x).pow 4).const_mul (D4 t)).div_const 24)).sub ((((hasDerivAt_id' x).pow 5).const_mul (D5 t)).div_const 120)).sub ((((hasDerivAt_id' x).pow 6).const_mul (D6 t)).div_const 720) using 1
  all_goals try rfl
  all_goals
    simp only [rem1,Function.comp_apply]
    ring

end Wild45
