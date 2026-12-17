import SelfNormalized.Section838Gaussian
import SelfNormalized.Section838Contract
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
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} (h:Window V E κ q s b μ)
include h

theorem Window.leg_abs (v:Fin k→ℝ) (hv:∀i,|v i|≤1) :
    |leg V E v| ≤ k*(k*(73*b^2*μ)):=by
  apply sum_uniform;intro i
  apply sum_uniform;intro j
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans (h.quad i j)

theorem Window.slope (Δ:Table k) (hd:∀i j,|Δ i j|≤1):
    |orthantSlope V s E Δ| ≤ k*(k*(73*b^2*μ))+k*(37*b^2*μ):=by
  let u:=fun i j w => Δ i j/2 * fitQuadratic (V i) (V j) w
  let v:=fun i w => (-s*Δ i i/2) * fitLinear (V i) w
  have ui (i j) : IntegrableOn (u i j) E (fitStd p) :=
    (((fit_quadratic_mem (V i) (V j)).integrable (by norm_num)).const_mul _).integrableOn
  have uj (i) : IntegrableOn (fun w=>∑j,u i j w) E (fitStd p) :=
    integrable_finset_sum _ (fun j _=>ui i j)
  have vi (i) : IntegrableOn (v i) E (fitStd p) := (lin_int (V i) E).const_mul _
  have eq : fitSlope V s Δ = fun w=>(∑i,∑j,u i j w)+∑i,v i w:=by
    funext w;unfold fitSlope EvenFit.fitSigned u v;ring
  change |∫w in E,fitSlope V s Δ w ∂fitStd p|≤_
  rw [eq,integral_add (integrable_finset_sum _ fun i _=>uj i)
      (integrable_finset_sum _ fun i _=>vi i),integral_finset_sum _ fun i _=>uj i,
      integral_finset_sum _ fun i _=>vi i]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · apply sum_uniform;intro i
    rw [integral_finset_sum _ fun j _=>ui i j]
    apply sum_uniform;intro j
    unfold u
    rw [integral_const_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hd i j])).trans (h.quad i j)
  · apply sum_uniform;intro i
    unfold v
    rw [integral_const_mul,abs_mul,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₁:=mul_le_of_le_one_right (abs_nonneg s) (hd i i)
    have hn:0≤b:=(abs_nonneg _).trans (h.tq.trans h.qb)
    have h₂:|s| * |Δ i i|/2≤b:=by linarith only [h₁,h.tq,h.qb,hn]
    exact (mul_le_mul h₂ (h.lin i) (abs_nonneg _) hn).trans_eq (by ring)
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
