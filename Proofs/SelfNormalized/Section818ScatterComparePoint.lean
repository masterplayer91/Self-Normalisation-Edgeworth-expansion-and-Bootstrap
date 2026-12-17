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

theorem square_id (d w:Vec n):1+V d w=∑i,(d i*w i)^2:=by unfold V;ring

theorem square_nn (d w:Vec n):0≤1+V d w:=by rw [square_id];positivity

theorem square_zero (d w:Vec n) (hz:1+V d w=0):U d w=0:=by
  rw [square_id] at hz
  have all:∀i∈Finset.univ,(d i*w i)^2=0:=(sum_eq_zero_iff_of_nonneg
    (fun (i:Fin n) _=>sq_nonneg (d i*w i))).mp hz
  exact sum_eq_zero (fun i hi=>sq_eq_zero_iff.mp (all i hi))

theorem abs_normal_iff (d w:Vec n) (tn:0≤t):
    |U d w/√(1+V d w)| ≤ t ↔ |U d w| ≤ t*√(1+V d w):=by
  rcases (square_nn d w).eq_or_lt with z|q
  · have id:=square_zero d w z.symm
    simp [id,←z,tn]
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (sqrt_pos.mpr q)]

theorem failure_abs (d w:Vec n) (lo:t*√(1+V d w) ≤ |U d w|)
    (hi:2*|U d w| ≤t*(1+(1+V d w))):
    w ∈ failure d t ∪ failure (-d) t:=by
  have su:U (-d) w= -U d w:=by simp [U,neg_mul]
  have sv:V (-d) w= V d w:=by simp [V,neg_mul]
  rcases le_total 0 (U d w) with h|h
  · rw [abs_of_nonneg h] at lo hi
    exact Or.inl ⟨lo,by linarith only [hi],square_nn d w⟩
  · rw [abs_of_nonpos h] at lo hi
    right
    unfold failure
    simp only [Set.mem_setOf_eq,su,sv]
    exact ⟨lo,by linarith only [hi],square_nn d w⟩

theorem off_failure (d w:Vec n) (tn:0≤t)
    (out:w ∉ failure d t ∪ failure (-d) t):
    |U d w/√(1+V d w)| ≤ t ↔ |2*U d w/(1+(1+V d w))| < t:=by
  have q:=square_nn d w
  have qp:0<1+(1+V d w):=by linarith only [q]
  have h:2*√(1+V d w)≤1+(1+V d w):=by
    nlinarith only [sq_nonneg (√(1+V d w)-1),sq_sqrt q]
  have a:=mul_le_mul_of_nonneg_left h tn
  rw [abs_normal_iff d w tn,abs_div,abs_of_pos qp,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),
    div_lt_iff₀ qp]
  constructor
  · intro l
    by_contra! u
    exact out (failure_abs d w (by linarith only [u,a]) (by linarith only [l,a]))
  · intro u
    by_contra! l
    exact out (failure_abs d w l.le u.le)

end OrdinaryWildThreeHalves.EvenFit.Scatter
