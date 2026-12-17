import PolynomialWindowCost
import FittedCubeTrial
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalFrequency EmpiricalTube EmpiricalMoments EmpiricalTwoBands TrueBoundedComponent EmpiricalCube OrdinaryCLT

theorem primitive_fitted_window {p k:ℕ}(F:Frame p k 2){M b ρ:ℝ}(mp:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃G c u D:ℝ,0<G ∧ 0<c ∧ 0≤u ∧ u<1 ∧ 0<D ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),momentBound P 4 M→
    (∀t∈band b (G*maxFreq n p),‖∫z,phase F t z ∂(P:Measure (Vec p))‖≤ρ)→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D/n ∧
      ∀x:Rows n p,x∉Z→‖fittedMean x‖≤1→(∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2)→
      ∀t∈band c (2*maxFreq n p),‖∫i,liftedPhase (fun j y=>features F j (cubeRows x y)) t i ∂indexLaw n‖≤u:=by
  let e:=(1-ρ)/40
  have ep:0<e:=by dsimp only [e];linarith
  have e3:3*e<1:=by dsimp only [e];linarith
  obtain ⟨K,kp,tail⟩:=PolynomialJitter.flag_uniform (p:=p) (by norm_num:0<(4:ℝ)) mp ep
  obtain ⟨C,L,c1,lp,gen⟩:=uniform_component (Ω:=Vec p) F K 1 b ρ e kp.le ep e3
  obtain ⟨U,u1,resc⟩:=fitted_window F
  have cp:0<C:=by linarith
  have up:0<U:=by linarith
  let G:=C*U*2
  have gp:0<G:=by dsimp only [G];positivity
  obtain ⟨D,dp,bd⟩:=polynomial_window_cost p k gp lp ep
  refine ⟨G,U*(C*b),ρ+11*e,D,gp,by positivity,by positivity,by dsimp only [e];linarith,dp,?_⟩
  intro n _ P mom window
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let R:=G*maxFreq n p
  have rp:0≤R:=by dsimp only [R,maxFreq];positivity
  obtain ⟨E,eb,good⟩:=gen (P:Measure (Vec p)) id measurable_id (tail P mom) n R rp window
  refine ⟨E,eb.trans (bd n (NeZero.pos n)),?_⟩
  intro x safe avg scale t ht
  have shift:centerShift x= -fittedMean x:=by ext j;dsimp only [centerShift,fittedMean];simp only [Pi.neg_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
  have x0:=((good x safe).1)
  have hi:‖t‖≤R/C/U:=by rw [show R/C/U=2*maxFreq n p by dsimp only [R,G];field_simp <;> ring];exact ht.2
  have m:=resc x (varianceScale x) scale x0 (by linarith) (by simpa only [shift,norm_neg] using avg) t ⟨ht.1,hi⟩
  exact m.trans (by linarith)
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.primitive_fitted_window
