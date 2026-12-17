import SelfNormalized.Section822Strip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

def guardHeight (n:ℕ) (H T s D:ℝ) :=
  H/√n + |s|/(2*n)*H^2 + (|s|/2+√D*T)/n

theorem incline_upper (n:ℕ) (J:Fin k↪Fin p) (h:Vec p→ℝ) (θ:Vec k) (s D:ℝ)
    (he:ε^2=1) (x:Vec p) (hg:x∈guard J h H T) :
    incline n ε J s D h θ x ≤ (∑j,|θ j|)*guardHeight n H T s D := by
  have he':|ε|=1:=by rw [←sqrt_sq_eq_abs,he,sqrt_one]
  have a(j:Fin k): linear n ε θ j*x (J j)+quadPart n s θ j*(x (J j))^2 ≤
      |θ j| *(H/√n+|s|/(2*n)*H^2) := by
    apply (le_abs_self _).trans
    refine (abs_add_le ..).trans ?_
    rw [linear,quadPart,abs_mul,abs_mul,abs_div,abs_mul,he',one_mul,abs_of_nonneg
      (sqrt_nonneg _),abs_div,abs_mul,abs_neg,abs_of_nonneg (by positivity:0≤2*(n:ℝ)),←sq_abs]
    have u:=hg.2 j
    rw [abs_of_nonneg (sq_nonneg |x (J j)|)]
    refine (add_le_add (mul_le_mul_of_nonneg_left u (by positivity:0≤|θ j| /√(n:ℝ)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) u 2) (by positivity:0≤|s| * |θ j| /(2*(n:ℝ))))).trans_eq ?_
    ring
  have b:(∑j,θ j)/(n:ℝ)*(s/2+√D*h x)≤(∑j,|θ j|)*((|s|/2+√D*T)/n):=by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg n:0≤(n:ℝ))]
    refine (mul_le_mul (div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _))
      (abs_add_le ..) (abs_nonneg _) (by positivity)).trans ?_
    rw [abs_div,abs_of_pos (by norm_num: (0:ℝ)<2),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (add_le_add_left
       (mul_le_mul_of_nonneg_left hg.1 (sqrt_nonneg _)) _) (by positivity)).trans_eq ?_
    ring
  have t:=sum_le_sum (s:=univ) (fun j _=>a j)
  rw [←sum_mul] at t
  unfold incline projection guardHeight
  rw [mul_add (∑j,|θ j|) _ ((_+_)/_)]
  exact add_le_add t b

end OrdinaryWildThreeHalves.EvenFit.Signed
