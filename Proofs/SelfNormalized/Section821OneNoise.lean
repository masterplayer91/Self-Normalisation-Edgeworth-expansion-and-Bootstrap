import SelfNormalized.Section821OneRecenter

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)

def gramNoise (J:Fin k→Fin p) (x:Rows n p) (w:Vec n):Table k:=
  fun i j=>(∑l,(w l^2-1)*(x l (J i)*x l (J j)))/(n:ℝ)

theorem gram_center_eq (J:Fin k→Fin p) (x:Rows n p) (w:Vec n) (i j:Fin k):
    raw J (resample x w) i j - (raw J x i j + gramNoise J x w i j)=
    (squareAvg w-2)*av id x (J i)*av id x (J j)-
      squareNoise x (J i) w*av id x (J j)-squareNoise x (J j) w*av id x (J i):=by
  let m:=av id x
  have e(h:Fin p):(∑l,w l^2*x l h)/n=squareNoise x h w + m h:=by
    simp only [squareNoise,sub_mul,one_mul,sum_sub_distrib,←mul_div_assoc,←sum_div,m,av,id_eq]
    ring
  have q(l:Fin n):resample x w l (J i)*resample x w l (J j)=
      x l (J i)*x l (J j)+(w l^2-1)*(x l (J i)*x l (J j))+
      w l^2*(m (J i)*m (J j))-w l^2*x l (J i)*m (J j)-w l^2*x l (J j)*m (J i):=by
    simp only [resample,m,av,id_eq];ring
  simp only [raw,gramNoise,q,sum_add_distrib,sum_sub_distrib,←sum_mul,add_div,sub_div,
    mul_div_right_comm (∑l,w l^2*x l (J i)),mul_div_right_comm (∑l,w l^2*x l (J j)),e]
  unfold squareAvg m;ring

theorem gram_center_bound (J:Fin k→Fin p) (x:Rows n p) (w:Vec n) (P:ProbabilityMeasure (Vec p)):
    √(total ((raw J (resample x w)-pop J P)-(raw J x-pop J P+gramNoise J x w))) ≤
    k*(2*∑i,centerBill x w (J i)):=by
  let S:=∑i,centerBill x w (J i)
  have nn(h:Fin p):0≤centerBill x w h:=by unfold centerBill squareAvg;positivity
  have sn:0≤S:=sum_nonneg fun _ _=>nn _
  have e(i):centerBill x w (J i)≤S:=single_le_sum (f:=fun i=>centerBill x w (J i))
    (fun _ _=>nn _) (mem_univ _)
  have aux(a b c d z:ℝ)(z0:0≤z):
      |(z-2)*a*b-c*b-d*a|≤3*(a^2+c^2+a^2*z)+3*(b^2+d^2+b^2*z):=by
    apply abs_le.mpr
    constructor <;>linarith only [mul_nonneg z0 (sq_nonneg (a+b)),mul_nonneg z0 (sq_nonneg (a-b)),
      sq_nonneg (a-b),sq_nonneg (a+b),sq_nonneg (c-b),sq_nonneg (c+b),sq_nonneg (d-a),
      sq_nonneg (d+a),sq_nonneg c,sq_nonneg d,sq_nonneg a,sq_nonneg b]
  refine sqrt_le_iff.mpr ⟨by change 0≤k*(2*S);positivity,?_⟩
  have q:(∑_i:Fin k,∑_l:Fin k,(2*S)^2)=(k*(2*S))^2:=by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  refine le_trans ?_ q.le
  apply sum_le_sum;intro i _
  apply sum_le_sum;intro j _
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [show ∀a b c d:ℝ,(a-b)-(c-b+d)=a-(c+d) by intros;ring,gram_center_eq]
  exact sq_le_sq.mpr ((aux _ _ _ _ _ (by unfold squareAvg;positivity)).trans
    (((add_le_add (e i) (e j)).trans_eq (two_mul S).symm).trans (le_abs_self _)))

end OrdinaryWildThreeHalves.EvenFit.One
