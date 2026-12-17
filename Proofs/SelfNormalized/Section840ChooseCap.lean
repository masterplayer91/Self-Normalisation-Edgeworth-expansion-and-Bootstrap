import SelfNormalized.Section840CoreStrip
import SelfNormalized.Section840ChooseSelect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
open One.Refit (contour)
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

variable [NeZero n] [NeZero p]
theorem limits (q:Limits n p k s Y κ K H T B c L M ρ) (J:Fin k↪Fin p)
    (h:Vec p→ℝ) (θ:Vec k) (e:energy θ≤contourSize k κ Y) :
    Strip n J h θ s H T B c ∧ Room n p k θ s (K*√(logSize n p)) B c L M ρ := by
  have kn:=zero_le_one.trans q.pos
  have ht:=q.tn
  have hh:=q.hn
  have ht':0≤guardHeight n H T s (logSize n p):=by unfold guardHeight;positivity
  have sz:(∑j,|θ j|) ≤ K*√(logSize n p):=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have a:(∑j,|θ j|)^2≤ k*energy θ:= by
      simpa [energy] using (sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun j => |θ j|))
    exact a.trans ((mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans q.energy)
  refine ⟨⟨q.hn,q.tn,q.bn,q.bh,q.bt,?_⟩,
    ⟨⟨?_,q.cutoff,le_mul_of_one_le_left (sqrt_nonneg _) q.pos⟩,q.mgf,q.tv⟩⟩
  · intro ε he x hx
    exact (incline_upper n J h θ s _ he x hx).trans
      ((mul_le_mul_of_nonneg_right sz ht').trans q.ceiling)
  · simpa [contour] using sz

#print axioms limits
end OrdinaryWildThreeHalves.EvenFit.Signed
