import CompactShiftedScore
import CompactCommonNoise
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand BootstrapInterpolation

/-- A positive-count reservoir smooths the same auxiliary test used at every
Lindeberg stage. Counts need not be multiples of the number of noise terms. -/
theorem positive_group_test {p:ℕ}[NeZero p](r G:ℕ)(pg:p+1<G){b ρ α B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(Bp:0<B):
    ∃K:ℝ, 0≤K ∧ ∀(I:Type)[Fintype I](μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→h≤1→α≤(Fintype.card I:ℝ)*h^2→G≤Fintype.card I→(Fintype.card I:ℝ)*h^2≤1→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀u:EV p,b≤‖u‖→‖u‖≤2*b→‖charFun μ u‖≤ρ)→
      let P:=finiteGroup I μ h
      let Q:=commonNoise p G (4*Real.pi*h/b)
      ∀A:Set (EV p),∀am:MeasurableSet A,
      let f:=step Q (indicatorTest A am)
      ContDiff ℝ r (step P f).value ∧ ∀j≤r,∀x,‖iteratedFDeriv ℝ j (step P f).value x‖≤K:=by
  have gp:0<G:=by omega
  obtain ⟨K,kp,score⟩:=compact_shifted_score (p:=p) r G pg bp rp rr (show 0<α/(2*G) by positivity) Bp
  refine ⟨K,kp,?_⟩
  intro I _ μ _ h hp h1 portion enough hi supp cent gap P Q A am f
  obtain ⟨m,total,mu,ml⟩:=balanced_groups gp enough
  have lower(i):α/(2*G)≤(m i:ℝ)*h^2:=by
    calc _ ≤ ((Fintype.card I:ℝ)*h^2)/(2*G):=div_le_div_of_nonneg_right portion (by positivity)
         _= ((Fintype.card I:ℝ)/(2*G))*h^2:=by ring
         _≤_:=mul_le_mul_of_nonneg_right (ml i) (sq_nonneg _)
  have upper(i):(m i:ℝ)*h^2≤1:=(mul_le_mul_of_nonneg_right (by exact_mod_cast mu i : (m i:ℝ)≤(Fintype.card I:ℝ)) (sq_nonneg _)).trans hi
  let laws:=fun i=>groupLaw μ (m i) h
  letI(i:Fin G):IsProbabilityMeasure (laws i):=groupProbability μ (m i) h
  let Q':=sumGroups (fun i=>addNoise (laws i) (compactNoise p) (4*Real.pi*h/b))
  have eqp:P=sumGroups laws:=join_groups I μ h m total
  have eqs:Q'=addNoise P Q 1:=by rw [eqp];exact common_noise_law laws _
  have eqn:(step P f).value=fun x=>Q'.real {y|x+y∈A}:=by
    change (step P (step Q (indicatorTest A am))).value=_
    rw [shift_common_step,eqs];funext x;exact step_indicator_probability _ A am x
  rw [eqn];exact score m μ hp h1 lower upper supp cent gap A am
end SelfNormalized.OrdinaryCLT
