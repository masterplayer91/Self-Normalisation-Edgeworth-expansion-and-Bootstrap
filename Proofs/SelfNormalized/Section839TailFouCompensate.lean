import SelfNormalized.Section839TailFouIntegral
import SelfNormalized.Section839Integrable
import SelfNormalized.Section838Dual
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
open OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant bil)
open Section811
set_option maxHeartbeats 3700000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

theorem fit_contour (θ : Vec k) (ξ : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    ((θ j : ℂ) - 2 * π * ξ j * Complex.I) = contour θ (fitFreq ξ) j := by
  unfold contour fitFreq
  push_cast;ring

theorem fit_compensate {q e K b v : ℝ} (vb : 0 ≤ v) (hc : e ≤ K) (bn : 0 ≤ b) :
    exp (q/2)*b ≤ exp ((q-v*e)/2)*(exp (v*K/2)*b) := by
  rw [←mul_assoc, ←exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hc vb])) bn

theorem fit_delta_eq (c κ T : ℝ) (ξ : EuclideanSpace ℝ (Fin k)) :
    (1+energy (fitFreq ξ))^6 * exp (-(fitDecay c κ)*min (energy (fitFreq ξ)) (T^2)) =
      fitDelta (fitDecay c κ) T ξ := by
  unfold fitDelta
  rw [fit_energy,min_comm,neg_mul]

theorem tilted_estimate [NeZero n] (data:dataClass P M κ U)
    (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (kp:0<κ) (cp:0<c) (gap:Gap3 ν c)
    {H T:ℝ} (g:Geometry (centeredDesign J x) univ B T (κ/8))
    (tp:0<T) (ts:|t|≤T/2) (θ:Vec k)
    (th:energy θ≤(T/2)^2) (hH:1≤H) (he:energy θ≤k*H^2) (sh:|t|≤H)
    (sm:width (fitV k B H) (pop J P) J x≤1/16)
    (rs:frequencyFee (B:=B) P F x r α J (fitV k B H)≤1/16)
    {v:ℝ≥0} (D A:Fin k→Vec p) (fac:∀j l,(∑i,A j i*A l i)=pop J P j l)
    (dual:∀i j,(∑l,D i l*A j l)=if i=j then 1 else 0) (ξ:EuclideanSpace ℝ (Fin k)):
    let z:= fun j=>((θ j : ℂ) - 2 * π * ξ j * Complex.I)
    let C:=fitAmp k v H (allowance P F J x r α B (fitV k B H))
    ‖(∫ w, ((1:ℝ):ℂ)*Complex.exp (∑j,z j*refitTrial P F J x t r α w j) ∂sample ν n) -
      (∫w,(density P F J x t r α ν D w:ℂ)*Complex.exp (∑j,z j*(fitFactor A w j:ℂ)) ∂fitStd p)‖ ≤
    exp ((bil (pop J P) θ θ-(v:ℝ)*energy θ)/2)*(C*fitDelta (fitDecay (exp (-2)*c) κ) T ξ):=by
  intro z C
  have d:∀j,pop J P j j=1:=fun j=>(gaussian_class_from_data P data).1 (J j) |>.2
  have eq:z=contour θ (fitFreq ξ):=funext (fit_contour θ ξ)
  rw [eq,density_transform P F J x t r α ν D A d fac dual]
  simp only [Complex.ofReal_one,one_mul]
  have l:=fitted_response P F J x t r α data wt bn mm kp cp gap g tp ts θ th hH he sh sm rs (fitFreq ξ)
  dsimp only at l
  rw [fit_delta_eq] at l
  refine l.trans ?_
  unfold C fitAmp
  rw [mul_assoc (exp (_ * _ / 2))]
  exact fit_compensate v.2 he (by
    have := allowance_nn P F J x r α B (fitV k B H)
    unfold fitDelta; positivity)

#print axioms tilted_estimate
end OrdinaryWildThreeHalves.EvenFit.One.Refit
