import SelfNormalized.Section818RealJoint
import SelfNormalized.Section818RealCubic
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

theorem cube_total [NeZero n] (θ:Vec k) (J:Fin k→Fin p) (y:Rows n p)
    (kp:1≤(k:ℝ)) (hn:0≤H) (e:energy θ≤k*H^2) (ts:|t|≤H)
    (third:∀j:Fin k,(∑i,|y i (J j)/√n|^3)≤Q):
    cubeRad θ t J y ≤ 64*(k:ℝ)^3*H^3*Q:=by
  have d j:(∑i,|centeredDesign J y i j|^3)≤8*Q:=by
    refine (centered_column_cubic (fun i=>y i (J j)/√n)).trans
      (mul_le_mul_of_nonneg_left (third j) (by norm_num)) |>.trans' ?_
    refine le_of_eq (sum_congr rfl (fun i _=>?_))
    rw [←sum_div]
    unfold centeredDesign
    congr 2;ring
  have z:(∑i,size (centeredDesign J y i)^3)≤√(k:ℝ)*(k*(8*Q)):=by
    refine (sum_le_sum (s:=univ) (fun i _=>sharp_size (centeredDesign J y i))).trans ?_
    rw [←mul_sum,sum_comm]
    have ds:=sum_le_sum (s:=univ) (fun j _=>d j)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ds
    exact mul_le_mul_of_nonneg_left ds (sqrt_nonneg _)
  have a i:=pow_le_pow_left₀ (rnon ..) (real_rad θ (centeredDesign J y i) kp hn e ts) 3
  have b:=sum_le_sum (s:=univ) (fun i _=>a i)
  simp only [mul_pow,←mul_sum] at b
  refine b.trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans_eq ?_)
  have h4:√(k:ℝ)^4=(k:ℝ)^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (by positivity)]
  linear_combination 64*k*H^3*Q*h4

end OrdinaryWildThreeHalves.EvenFit
