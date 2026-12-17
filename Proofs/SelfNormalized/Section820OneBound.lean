import SelfNormalized.Section820OneUnion
import SelfNormalized.Section820OnePrecise
import SelfNormalized.Section820OneNested
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open SelfNormalized.WildCube (curve)
open Drop Section811.Bridge

/-- Original samples on which the initial screening and re-screening
together can cost more than ρ in rank with conditional probability >ρ. -/
def dropout (ν:ProbabilityMeasure ℝ) (b₀ b s ρ:ℝ):Set (Rows n p):=
  {x|ρ<(sample ν n).real {w|ρ<refitDrop ν b₀ b s (x,w)}}

theorem dropout_measurable (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (b₀ b s ρ:ℝ):
    MeasurableSet (dropout (n:=n) (p:=p) ν b₀ b s ρ):=by
  have h:=measurableSet_lt (measurable_const (a:=ρ)) (charge_event (n:=n) P ν b₀ b s).meas
  exact measurableSet_lt (measurable_const (a:=ρ))
    (measurable_measure_prodMk_left (ν:=sample ν n) h).ennreal_toReal

/-- Conditional error at resolution ρ.  The sharp resolution D³/n is
available if p≤n or n≤D⁴. In between, the statement holds for ρ³≥D⁵/n². -/
theorem dropout_bound {M₆ η b₀ b:ℝ} (wt:weightClass ν B)
    (mn:0≤M) (an:0≤M₆) (up:0<U) (ep:0<η) (bp:0<b) (bu:b≤1/2)
    (op:0<b₀) (ou:b₀≤1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p))(A:Matrix (Fin p) (Fin p) ℝ),
      Section811.dataClass6 P M κ U M₆ →
      (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
      ∀s:ℝ,curve A s∈Icc η (1-η) →
      ∀ρ:ℝ,logSize n p^3/n ≤ ρ → (p≤n ∨ logSize n p^5/n^2 ≤ ρ^3) →
      (sample P n).real (dropout ν b₀ b s ρ) ≤ C*ρ:=by
  obtain ⟨K,kp,h⟩:=refit_deletion_refined (κ:=κ) wt mn an up ep bp bu op ou
  let a:=min b b₀
  let T:=(Drop.stretch a B)^6*M₆
  let E:=sixthConst T a
  have ap:0<a:=lt_min bp op
  have tn:0≤T:=by unfold T;positivity
  have en:0≤E:=by unfold E sixthConst;positivity
  refine ⟨2*(K+E),by positivity,?_⟩
  intro n p _ _ P A data fac s central ρ lo which
  let D:=logSize n p
  let r:=D^3/n
  have d1:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le d1
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<r:=by unfold r;positivity
  have pos:0<ρ:=rp.trans_le lo
  have eq:D^5/n^2=r^2/D:=by unfold r;field_simp;ring
  have r3:r^3≤ρ^3:=pow_le_pow_left₀ rp.le lo 3
  by_cases hi:D^5/n^2 ≤ ρ^3
  · have q:=nested_markov (h n p P A data fac s central) pos
    refine q.trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos pos)]
    rw [eq] at hi
    have h1:=mul_le_mul_of_nonneg_left (add_le_add hi r3) kp.le
    refine h1.trans ?_
    nlinarith only [mul_nonneg en (pow_nonneg pos.le 3)]
  · have pn: (p:ℝ)≤n:=by exact_mod_cast which.resolve_right hi
    rw [eq] at hi
    have rr:r^3≤r^2/D:=r3.trans (le_of_not_ge hi)
    have ru:r≤1:=by
      have t:=rr.trans (div_le_self (sq_nonneg r) d1)
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos rp)
      nlinarith only [t]
    have rt:rate n p≤1:=by
      have u:(rate n p)^2≤1:=rate_squared.le.trans ru
      nlinarith
    have u:=drop_conditioned (s:=s) P data wt an bp bu op ou rt pos
    have q:=sixth_price_refined tn ap rt
    rw [rate_squared] at q
    have y:price6 n p T a * D^2 ≤ E * (r^2/D + r^2/D):=
      q.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl rr) en)
    have z:price6 n p T a ≤ E*(r^2/D + r^2/D)/D^2:=(le_div_iff₀ (sq_pos_of_pos dp)).mpr y
    refine u.trans ((mul_le_mul pn z (show 0≤price6 n p T a by unfold price6;positivity) np.le).trans ?_)
    rw [show (n:ℝ)*(E*(r^2/D + r^2/D)/D^2)=2*E*r by unfold r;field_simp;ring]
    exact mul_le_mul (by linarith) lo rp.le (by positivity)
#print axioms dropout_bound

end OrdinaryWildThreeHalves.EvenFit.One
