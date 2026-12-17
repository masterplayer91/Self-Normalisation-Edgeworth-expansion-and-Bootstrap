import SelfNormalized.Section822Pair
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

def mass (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) :=
  1+size (pick J x)+√|h x|

theorem mass_ge (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) : 1≤mass J h x := by
  unfold mass size
  linarith [sqrt_nonneg (energy (pick J x)),sqrt_nonneg |h x|]

theorem mass_bound (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) :
    mass J h x ^ 4 ≤ 64 * wallet J h x := by
  have four (a b:ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
    have q:(a+b)^2≤2*(a^2+b^2):=by nlinarith [sq_nonneg (a-b)]
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) q 2, sq_nonneg (a^2-b^2)]
  have t: (√|h x|)^4=h x^2:=by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (abs_nonneg _),sq_abs]
  have u:size (pick J x)^4≤quart J x:=size_four _
  unfold mass wallet
  nlinarith only [four (1+size (pick J x)) (√|h x|), four 1 (size (pick J x)),t,u,
    sq_nonneg (h x),show 0≤quart J x by unfold quart;positivity]

theorem mass_bound3 (J:Fin k→Fin p) (h:Vec p→ℝ) (x:Vec p) :
    mass J h x ^ 3 ≤ 64 * wallet J h x :=
  (pow_le_pow_right₀ (mass_ge J h x) (by decide:3≤4)).trans (mass_bound J h x)

def guard (J:Fin k→Fin p) (h:Vec p→ℝ) (H T:ℝ) :=
  {x:Vec p| |h x|≤T ∧ ∀j, |x (J j)|≤H}

theorem guard_meas (J:Fin k→Fin p) (hm:Measurable h) (H T:ℝ) :
    MeasurableSet (guard J h H T) :=
by
    change MeasurableSet ({x| |h x| ≤ T} ∩ {x:Vec p| ∀j, |x (J j)|≤H})
    rw [Set.setOf_forall]
    exact (measurableSet_le hm.abs measurable_const).inter
      (MeasurableSet.iInter fun j=>measurableSet_le (measurable_pi_apply (J j)).abs measurable_const)

theorem guard_price (J:Fin k→Fin p) {H T B:ℝ} (hn:0≤H) (tn:0≤T) (bn:0≤B)
    (bh:1≤B*H^4) (bt:1≤B*T^2) (x:Vec p) (bad:x∉guard J h H T) :
    1 ≤ B*wallet J h x := by
  by_cases t:|h x|≤T
  · have e:¬∀j, |x (J j)|≤H:=fun h'=>bad ⟨t,h'⟩
    obtain ⟨j,jh⟩:=not_forall.mp e
    have u:=pow_le_pow_left₀ hn (le_of_not_ge jh) 4
    rw [pow_abs,abs_of_nonneg (show 0≤ x (J j)^4 by positivity)] at u
    have w: x (J j)^4 ≤ quart J x := by
      unfold quart
      refine (single_le_sum (s:=univ) (f:=fun j=>x (J j)^4) (fun _ _=>by positivity)
        (mem_univ j)).trans (le_mul_of_one_le_left (by positivity) ?_)
      exact_mod_cast (show 1≤k from Nat.one_le_of_lt j.isLt)
    refine bh.trans (mul_le_mul_of_nonneg_left (u.trans (w.trans ?_)) bn)
    unfold wallet
    linarith [sq_nonneg (h x),show 0≤quart J x by unfold quart;positivity]
  · exact bt.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ tn (le_of_not_ge t) 2).trans
      (wallet_bounds J h x).1) bn)

end OrdinaryWildThreeHalves.EvenFit.Signed
