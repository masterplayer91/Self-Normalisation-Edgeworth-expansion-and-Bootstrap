import ActualTwoLevels
import EmpiricalSixthWidth
import LiftGapFrame

open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalFrequency EmpiricalTube EmpiricalMoments EmpiricalTwoBands TrueBoundedComponent EmpiricalCube OrdinaryCLT
theorem polynomial_window_cost_power (p k m:ℕ){A L e:ℝ}(ap:0<A)(lp:0<L)(ep:0<e):
    ∃D:ℝ,0<D ∧ ∀n:ℕ,0<n→budget n k L (A*maxFreq n p) e≤D/(n:ℝ)^m:=by
  let d:=11+5*p;let J:=d*k
  let c:=e^2/64
  let V:=2+2*L*A
  have cp:0<c:=by dsimp [c];positivity
  have vp:0<V:=by dsimp [V];positivity
  obtain ⟨U,up,dec⟩:=absorb_exp (J+m) cp
  obtain ⟨W,wp,dec1⟩:=absorb_exp m (show 0<e^2/16 by positivity)
  refine ⟨4*V^k*U+W,by positivity,?_⟩
  intro n hn
  let x:ℝ:=n
  have xp:0<x:=by dsimp [x];exact_mod_cast hn
  have x1:1≤x:=by dsimp [x];exact_mod_cast hn
  have xd:1≤x^d:=one_le_pow₀ x1
  have fr:maxFreq n p=x^d:=by dsimp only [maxFreq,x,d];norm_cast
  have step:0≤2*L*(A*x^d):=by positivity
  have bd:((⌈2*L*(A*x^d)⌉₊+1:ℕ):ℝ)≤V*x^d:=by
    rw [Nat.cast_add,Nat.cast_one];have z:=Nat.ceil_lt_add_one step
    dsimp only [V];nlinarith only [z,xd]
  have bdk:((⌈2*L*(A*x^d)⌉₊+1:ℕ):ℝ)^k≤V^k*x^J:=by simpa only [mul_pow,←pow_mul,J] using pow_le_pow_left₀ (Nat.cast_nonneg _) bd k
  have bound:=mul_le_mul_of_nonneg_right bdk (show 0≤4*exp (-(c*x)) by positivity)
  have wb:=mul_le_mul_of_nonneg_right bound (pow_nonneg xp.le m)
  have dw:=mul_le_mul_of_nonneg_left (dec xp.le) (show 0≤4*V^k by positivity)
  have d1:=dec1 xp.le
  rw [le_div_iff₀ (pow_pos xp m)];unfold budget cost;rw [fr]
  change (((⌈2*L*(A*x^d)⌉₊+1:ℕ):ℝ)^k*4*exp (-x*e^2/64)+exp (-x*e^2/16))*x^m≤_
  rw [show -x*e^2/64= -(c*x) by dsimp only [c];ring,
      show -x*e^2/16= -((e^2/16)*x) by ring]
  rw [pow_add] at dw
  linarith only [wb,dw,d1]
theorem standardized_fitted_window_power (m:ℕ) {p k d:ℕ}(F:Frame p k d){b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃c u:ℝ,0<c ∧ 0≤u ∧ u<1 ∧ ∀A:ℝ,0<A→∃G D:ℝ,0<G ∧ 0<D ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→
    (∀t∈band b (G*maxFreq n p),‖∫z,phase F t z ∂(P:Measure (Vec p))‖≤ρ)→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D/(n:ℝ)^m ∧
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
  obtain ⟨D,dp,bd⟩:=polynomial_window_cost_power p k m gp lp ep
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

/-- Conditions used solely for transporting the frequency coordinates after empirical
centering and rescaling. They are kept separate from the frequency exception. -/
def regularCoordinates {p n : ℕ} (x : Rows n p) : Prop :=
  ‖fittedMean x‖ ≤ 1 ∧ ∀ j, 1/2 ≤ varianceScale x j ∧ varianceScale x j ≤ 2

theorem next_standard_and_window {n p k d : ℕ} [NeZero n]
    (F : Frame p k d) (x : Rows n p) (good : regularCoordinates x) {c R u : ℝ}
    (w : ∀t∈band c R, ‖∫i,liftedPhase (fun j y=>features F j (cubeRows x y)) t i ∂indexLaw n‖≤u) :
    let Q := standardizedFitted x (varianceScale x)
    standardRows Q ∧ localBand F Q c R u := by
  intro Q
  constructor
  · apply standardizedFitted_std
    intro j
    by_contra! h
    have hz : varianceScale x j = 0 := by simp [varianceScale, Real.sqrt_eq_zero_of_nonpos h]
    have g:=(good.2 j).1
    rw [hz] at g
    norm_num at g
  · intro t ht
    change ‖∫z,phase F t z ∂(indexLaw n).map (cubeRows x)‖≤u
    rw [integral_map (measurable_of_finite _).aemeasurable (phase_meas F t).aestronglyMeasurable]
    exact w t ht

/-- The two finite-frequency exceptions can both be charged at order n^(-2).
The second estimate is conditional on each realized regular parent, uniformly in
its sixth moment. The population gap is used only for the original population. -/
theorem prepivot_two_quartic_windows {p k : ℕ} (F : Frame p k 4)
    {b ρ A : ℝ} (bp : 0<b) (r0 : 0≤ρ) (r1 : ρ<1) (ap : 0<A) :
    ∃ c₁ u₁ c₂ u₂ L D₁ D₂ : ℝ, 0<c₁ ∧ 0≤u₁ ∧ u₁<1 ∧
      0<c₂ ∧ 0≤u₂ ∧ u₂<1 ∧ 0<L ∧ 0<D₁ ∧ 0<D₂ ∧
      ∀(n : ℕ)[NeZero n](P : RowLaw p), standardRows P → liftGap P 4 b ρ →
        ∃Z : Set (Rows n p),
          (Measure.pi (fun _ : Fin n=>(P:Measure (Vec p)))).real Z ≤ D₁/(n:ℝ)^2 ∧
          ∀x∉Z, regularCoordinates x →
            let Q := standardizedFitted x (varianceScale x)
            localBand F Q c₁ (L*maxFreq n p) u₁ ∧
            ∃S : Set (Rows n p),
              (Measure.pi (fun _ : Fin n=>(Q:Measure (Vec p)))).real S ≤ D₂/(n:ℝ)^2 ∧
              ∀y∉S, regularCoordinates y →
                localBand F (standardizedFitted y (varianceScale y)) c₂ (A*maxFreq n p) u₂ := by
  obtain ⟨c,u,cp,up,ul,w₁⟩ := standardized_fitted_window_power 2 F bp r0 r1
  obtain ⟨t,v,tp,vp,vl,w₂⟩ := standardized_fitted_window_power 2 F cp up ul
  obtain ⟨L,D₂,lp,d₂,inner⟩ := w₂ A ap
  obtain ⟨G,D₁,gp,d₁,outer⟩ := w₁ L lp
  refine ⟨c,u,t,v,L,D₁,D₂,cp,up,ul,tp,vp,vl,lp,d₁,d₂,?_⟩
  intro n _ P std gap
  obtain ⟨Z,ze,ok⟩ := outer n P std (fun w hw => EmpiricalTube.liftGap_frame F P bp.le gap w hw.1)
  refine ⟨Z,ze,?_⟩
  intro x hx gx
  have q := next_standard_and_window F x gx (ok x hx gx.1 gx.2)
  refine ⟨q.2,?_⟩
  obtain ⟨S,se,sok⟩ := inner n _ q.1 q.2
  exact ⟨S,se,fun y hy gy=>(next_standard_and_window F y gy (sok y hy gy.1 gy.2)).2⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.polynomial_window_cost_power
#print axioms SelfNormalized.EmpiricalReservoir.prepivot_two_quartic_windows
