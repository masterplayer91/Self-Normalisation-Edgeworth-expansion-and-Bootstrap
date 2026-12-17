import SelfNormalized.Section838Continuity
import SelfNormalized.Section838Pop
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
open EvenFit.One.Trilinear (tensor unit)
theorem linear_time (g:ℝ→Vec p→ℝ) (t:ℝ) (E:Set (Vec p)) (h:∀w,
    g t w-g 0 w=t*(g 1 w-g 0 w)) (i:∀s,Integrable (g s) (fitStd p)):
    (∫w in E,g t w ∂fitStd p) =
    (∫w in E,g 0 w ∂fitStd p)+t*((∫w in E,g 1 w ∂fitStd p)-(∫w in E,g 0 w ∂fitStd p)):=by
  rw [add_comm,← sub_eq_iff_eq_add,←integral_sub (i t).integrableOn (i 0).integrableOn,
    ←integral_sub (i 1).integrableOn (i 0).integrableOn,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall h)

theorem skew_time (V:Fin k→Vec p) (u:Vec k) (t:ℝ) (w:Vec p):
    rowSkew V t u w-rowSkew V 0 u w=t*(rowSkew V 1 u w-rowSkew V 0 u w):=by
  have eq (t:ℝ) (i):fitDirection V (squareDir t u) i = t*fitDirection V (squareDir 1 u) i:=by
    simp only [fitDirection,squareDir,mul_sum]
    apply sum_congr rfl;intro j _;ring
  have eq' (t:ℝ) : fitQuadratic (fitDirection V u) (fitDirection V (squareDir t u)) w =
      t*fitQuadratic (fitDirection V u) (fitDirection V (squareDir 1 u)) w:=by
    unfold fitQuadratic
    rw [mul_sum]
    apply sum_congr rfl;intro i _
    rw [mul_sum]
    apply sum_congr rfl;intro j _
    rw [eq t j];ring
  dsimp only [rowSkew]
  rw [eq' t,eq' 0]
  ring

theorem slope_time (V:Fin k→Vec p) (Δ:Table k) (t:ℝ) (w:Vec p):
    fitSlope V t Δ w-fitSlope V 0 Δ w=t*(fitSlope V 1 Δ w-fitSlope V 0 Δ w):=by
  simp only [fitSlope,EvenFit.fitSigned,add_sub_cancel_left,add_sub_add_left_eq_sub,
    ←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

variable (law:dataClass P M κ U) (fac:∀i j,(∑a,F i a*F j a)=correl P i j)
include law fac
theorem affine_time_cont (j:Fin k→Fin p) (g:ℝ→Vec p→ℝ)
    (h:∀t w,g t w-g 0 w=t*(g 1 w-g 0 w)) (i:∀s,Integrable (g s) (fitStd p)):
    Continuous (fun s=>∫w in cone F j s,g s w ∂fitStd p):=by
  have a (s):=linear_time g s (cone F j s) (h s) i
  simp_rw [a]
  have hc (t):=cone_cont law fac j (i t)
  exact (hc 0).add (continuous_id.mul ((hc 1).sub (hc 0)))

theorem tensor_cont (j:Fin k→Fin p) (V:Fin k→Vec p) (a b c:Fin k):
    Continuous (fun s=>tensor V s (cone F j s) a b c):=by
  have cont (u):=affine_time_cont law fac j (fun t=>rowSkew V t u) (skew_time V u)
    (fun t=>(row_skew_mem V t u).integrable (by norm_num))
  unfold tensor EvenFit.One.Trilinear.coeff
  exact (((cont _).sub (cont _)).sub (cont _)).sub (cont _) |>.div_const _

theorem slope_cont (j:Fin k→Fin p) (V:Fin k→Vec p) (Δ:Table k):
    Continuous (fun s=>orthantSlope V s (cone F j s) Δ):=by
  exact affine_time_cont law fac j (fun t=>fitSlope V t Δ) (slope_time V Δ)
    (fun t=> ((EvenFit.fit_signed_mem V Δ t).integrable (by norm_num)).sub (integrable_const 1))
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
