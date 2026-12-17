import SelfNormalized.Section822RankSign
import SelfNormalized.Section822RankEnergy

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



def signCost (K δ:ℝ):=K^2+8+1/(δ/2)*12
theorem sign_cost_nonneg (K:ℝ) {δ:ℝ} (dp:0<δ):0≤signCost K δ:=by
  unfold signCost;positivity

theorem interpolate_rank {x y y₀ p q u v w h a K δ:ℝ}
    (dp:0<δ) (du:δ<1/2) (kn:0≤K) (wn:0≤w)
    (xy:x^2+y^2≤h) (xy₀:x^2+y₀^2≤h)
    (pu:|p-u|≤a) (qv:|q-v|≤a)
    (loc:|v-u|≤δ/2→|y-y₀|≤K*w*|v-u|):
    |(q+y-(p+x))-(q-p+(y₀-x))| ≤
      |q-p+(y₀-x)|/2 + signCost K δ*(a^2+h+w^2):=by
  let E:=a^2+h+w^2
  have X:=sq_nonneg x
  have Y:=sq_nonneg y
  have T:=sq_nonneg y₀
  have S:=sq_nonneg w
  have D:=sq_nonneg a
  have hn:0≤h:=by linarith only [xy,X,Y]
  have A:=pow_le_pow_left₀ (abs_nonneg _) pu 2
  have B:=pow_le_pow_left₀ (abs_nonneg _) qv 2
  rw [sq_abs] at A B
  have b:(q-p+(y₀-x)-(v-u))^2≤8*E:=by
    unfold E
    linarith only [sq_nonneg ((q-v)+(p-u)),sq_nonneg (y₀+x),
      sq_nonneg ((q-v)-(p-u)-(y₀-x)),A,B,xy₀,hn,S]
  have c:(q+y-(p+x)-(q-p+(y₀-x)))^2≤4*E:=by
    unfold E;linarith only [X,xy,xy₀,sq_nonneg (y+y₀),D,S]
  refine (sign_interpolation (u:=v-u) (half_pos dp) (by linarith) wn kn ?_).trans ?_
  · intro sm
    rw [show q+y-(p+x)-(q-p+(y₀-x))=y-y₀ by ring]
    exact loc sm
  · unfold signCost
    rw [add_mul (K^2+8),add_mul (K^2),mul_assoc (1/(δ/2))]
    refine add_le_add le_rfl (add_le_add (add_le_add ?_ b)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · exact mul_le_mul_of_nonneg_left (by linarith only [hn,D]) (sq_nonneg _)
    · change _ ≤ 12*E
      linarith only [b,c]

end OrdinaryWildThreeHalves.EvenFit.One
