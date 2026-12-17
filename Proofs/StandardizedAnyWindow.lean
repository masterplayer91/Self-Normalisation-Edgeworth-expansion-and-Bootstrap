import PolynomialWindowCost
import FittedCubeTrial
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalFrequency EmpiricalTube EmpiricalMoments EmpiricalTwoBands TrueBoundedComponent EmpiricalCube OrdinaryCLT

theorem variance_one_budget {p:ℕ}(P:RowLaw p)(std:standardRows P):momentBound P 2 1:=by
  intro j
  have id:(fun x:Vec p=>|x j|^(2:ℝ))=(fun x=>x j*x j):=by
    funext x;rw [Real.rpow_two,sq_abs,pow_two]
  rw [id]
  have hh:(∫x:Vec p,x j*x j ∂(P:Measure (Vec p)))=1:=(std j).2
  refine ⟨?_,hh.le⟩
  by_contra h;rw [integral_undef h] at hh;norm_num at hh

/-- Standardized second moments fix a bounded core simultaneously at all
empirical levels. Its constants are independent of all fitted fourth moments.
The output upper frequency multiplier can be chosen after the cutoff and gap. -/
theorem standardized_fitted_window {p k d:ℕ}(F:Frame p k d){b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃c u:ℝ,0<c ∧ 0≤u ∧ u<1 ∧ ∀A:ℝ,0<A→∃G D:ℝ,0<G ∧ 0<D ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→
    (∀t∈band b (G*maxFreq n p),‖∫z,phase F t z ∂(P:Measure (Vec p))‖≤ρ)→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D/n ∧
      ∀x:Rows n p,x∉Z→‖fittedMean x‖≤1→(∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2)→
      ∀t∈band c (A*maxFreq n p),‖∫i,liftedPhase (fun j y=>features F j (cubeRows x y)) t i ∂indexLaw n‖≤u:=by
  let e:=(1-ρ)/40
  have ep:0<e:=by dsimp only [e];linarith
  have e3:3*e<1:=by dsimp only [e];linarith
  obtain ⟨K,kp,tail⟩:=PolynomialJitter.flag_uniform (p:=p) (by norm_num:0<(2:ℝ)) (by norm_num:0≤(1:ℝ)) ep
  obtain ⟨C,L,c1,lp,gen⟩:=uniform_component (Ω:=Vec p) F K 1 b ρ e kp.le ep e3
  obtain ⟨U,u1,resc⟩:=fitted_window F
  have cp:0<C:=by linarith
  have up:0<U:=by linarith
  refine ⟨U*(C*b),ρ+11*e,by positivity,by positivity,by dsimp only [e];linarith,?_⟩
  intro A ap
  let G:=C*U*A
  have gp:0<G:=by dsimp only [G];positivity
  obtain ⟨D,dp,bd⟩:=polynomial_window_cost p k gp lp ep
  refine ⟨G,D,gp,dp,?_⟩
  intro n _ P std window
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let R:=G*maxFreq n p
  have rp:0≤R:=by dsimp only [R,maxFreq];positivity
  obtain ⟨E,eb,good⟩:=gen (P:Measure (Vec p)) id measurable_id (tail P (variance_one_budget P std)) n R rp window
  refine ⟨E,eb.trans (bd n (NeZero.pos n)),?_⟩
  intro x safe avg scale t ht
  have shift:centerShift x= -fittedMean x:=by ext j;dsimp only [centerShift,fittedMean];simp only [Pi.neg_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
  have x0:=((good x safe).1)
  have hi:‖t‖≤R/C/U:=by rw [show R/C/U=A*maxFreq n p by dsimp only [R,G];field_simp <;> ring];exact ht.2
  have m:=resc x (varianceScale x) scale x0 (by linarith) (by simpa only [shift,norm_neg] using avg) t ⟨ht.1,hi⟩
  exact m.trans (by linarith)
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.standardized_fitted_window
