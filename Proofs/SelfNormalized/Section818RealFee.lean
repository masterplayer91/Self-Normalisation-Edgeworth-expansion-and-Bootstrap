import SelfNormalized.Section818RealJoint
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

theorem fee_row (a:Vec k) (t:ℝ) {X Y:Vec k} {R:ℝ} (_rn:0≤R)
    (cap:∀j,|X j|≤R ∧ |Y j|≤R) (bn:0≤B):
    let u:=contour a 0
    entryFee B (linearWave u X) (quadraticWave u t X)
      (linearWave u Y) (quadraticWave u t Y) ≤
      (B+B^2*|t| *R) * ∑j,|a j| *|X j-Y j|:=by
  intro u
  have w j:‖u j‖=|a j|:=by simp [u,contour,waveArgument]
  have l:‖linearWave u X-linearWave u Y‖≤∑j,|a j| *|X j-Y j|:=by
    rw [linearWave,linearWave,←sum_sub_distrib]
    refine (norm_sum_le ..).trans (sum_le_sum (fun j _=>?_))
    rw [←mul_sub,←Complex.ofReal_sub,norm_mul,w,Complex.norm_real,Real.norm_eq_abs]
  have q:‖quadraticWave u t X-quadraticWave u t Y‖≤
      |t| *R*(∑j,|a j| *|X j-Y j|):=by
    rw [quadraticWave,quadraticWave,←sum_sub_distrib,mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum (fun j _=>?_))
    rw [←mul_sub,sq_sub_sq,←Complex.ofReal_add,←Complex.ofReal_sub,norm_mul,norm_mul,
      norm_div,norm_mul,w,Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,Real.norm_eq_abs,Complex.norm_ofNat]
    have m:= (abs_add_le ..).trans (add_le_add (cap j).1 (cap j).2)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m (abs_nonneg _))
      (by positivity:0≤|a j| *|t|/2)).trans_eq ?_
    ring
  exact (add_le_add (mul_le_mul_of_nonneg_left l bn)
    (mul_le_mul_of_nonneg_left q (sq_nonneg B))).trans_eq (by ring)

theorem fee_total (a:Vec k) (t:ℝ) (J:Fin k→Fin p) (x y:Rows n p) {R:ℝ} (rn:0≤R)
    (cap:∀j,(∑i,|centeredDesign J x i j-centeredDesign J y i j|)≤R ∧
      ∀i,|centeredDesign J x i j|≤R ∧ |centeredDesign J y i j|≤R)
    (bn:0≤B) (hn:0≤H) (ts:|t|≤H) (ea:energy a≤k*H^2):
    moveFee B a t J x y ≤ (B+B^2*H*R) * (k*H*R) :=by
  have r:=sum_le_sum (s:=univ) (fun i _=>fee_row a t rn
    (X:=centeredDesign J x i) (Y:=centeredDesign J y i) (fun j=>(cap j).2 i) bn)
  simp only [←mul_sum] at r
  refine r.trans ?_
  rw [sum_comm]
  refine mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ts (sq_nonneg _)) rn)) ?_ (by positivity) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fit_abs_sum a hn ea) rn)
  rw [sum_mul]
  exact sum_le_sum fun j _=>by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (cap j).1 (abs_nonneg _)

end OrdinaryWildThreeHalves.EvenFit
