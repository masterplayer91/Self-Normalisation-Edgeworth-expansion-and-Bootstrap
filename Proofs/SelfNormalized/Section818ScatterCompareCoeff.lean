import SelfNormalized.Section818ScatterFail
import SelfNormalized.Section818ScatterDesign
import SelfNormalized.Section818LargePair
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

open TwoSided FineStrip
open SelfNormalized.WildCube (wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
variable {p:ℕ} {c:ℝ}

theorem coeff_id (x:Rows n p) (w:Vec n) (j:Fin p) (i:Fin n):
    coeff x j i*w i=resample x w i j/√n:=by
  unfold coeff centeredDesign resample
  ring

theorem sum_id (x:Rows n p) (w:Vec n) (j:Fin p):
    U (coeff x j) w=(∑i,resample x w i j)/√n:=by
  simp_rw [U,coeff_id,←sum_div]

theorem scatter_id (x:Rows n p) (w:Vec n) (j:Fin p):
    1+V (coeff x j) w=coordinateEmpiricalSquare j (resample x w):=by
  simp only [V,coeff_id,div_pow,sq_sqrt (Nat.cast_nonneg n),←sum_div,coordinateEmpiricalSquare]
  ring

theorem column_id [NeZero n] (x:Rows n p) (w:Vec n) (j:Fin p):
    column (resample x w) j=U (coeff x j) w/√(1+V (coeff x j) w):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rw [sum_id,scatter_id,coordinateEmpiricalSquare,sqrt_div (by positivity),
    div_div_div_cancel_right₀ (sqrt_pos.mpr np).ne']
  rfl

theorem screened_event [NeZero p] (x:Rows n p) (w:Vec n) (tn:0≤t):
    maximum .absolute (resample (screen c x) w)≤t ↔
    ∀j∈keepColumns c x,|column (resample x w) j|≤t:=by
  rw [maximum_le_iff]
  change (∀j,|column (resample (screen c x) w) j|≤t)↔_
  constructor
  · intro h j hj
    have lostj:j∉lost c x:=by rw [mem_lost];exact (mem_keep ..).mp hj
    simpa only [column,resample,screen,if_neg lostj] using h j
  · intro h j
    by_cases lostj:j∈lost c x
    · simpa [column,resample,screen,lostj] using tn
    · have hj:j∈keepColumns c x:=by rw [mem_keep,←mem_lost];exact lostj
      simpa only [column,resample,screen,if_neg lostj] using h j hj

end OrdinaryWildThreeHalves.EvenFit.Scatter
