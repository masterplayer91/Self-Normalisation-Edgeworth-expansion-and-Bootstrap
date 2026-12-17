import KeptScatterIdentity
open MeasureTheory Real Set Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalTwoBands EmpiricalOrdinary EmpiricalTube PolynomialBandShift
variable {p:ℕ}[NeZero p]
def covarianceCore {n:ℕ}[NeZero n](K κ:ℝ)(z:Rows n p):Prop:=
  1/2≤keptAmp K z ∧ (∀ᵐ y ∂stdKeptLaw K z,‖y‖≤sqrt p*(2*K)) ∧
  (∀u:EV p,∫y,⟪y,u⟫ ∂stdKeptLaw K z=0) ∧
  (∀u:EV p,κ/2*‖u‖^2≤∫y,(⟪y,u⟫)^2 ∂stdKeptLaw K z)

theorem covariance_of_table {n:ℕ}[NeZero n](P:RowLaw p){κ Λ K e:ℝ}
    (std:standardRows P)(spec:spectralBounds P κ Λ)(ep:0≤e)(es:e≤1/2)(ab:6*(p:ℝ)*e≤κ)
    (z:Rows n p)(ok:∀t:Term p,|ravg (trimTerm K t) z-∫y,rawTerm t y ∂(P:Measure (V p))|≤e):
    covarianceCore K κ z:=by
  haveI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  have amp:|keptAmp K z-1|≤e:=by
    rw [amp_formula];simpa [rawTerm,factor] using ok (none,none)
  have wlo:1/2≤keptAmp K z:=by linarith [(abs_le.mp amp).1]
  have wp:0<keptAmp K z:=by linarith
  have wu:keptAmp K z≤1:=(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have small(j:Fin p):|firstMom K z j|≤e:=by
    have q:=ok (none,some j)
    simpa [rawTerm,factor,(std j).1,firstMom] using q
  have close(i j:Fin p):|secondMom K z i j-correl P i j|≤e:=ok (some i,some j)
  have normEq(u:EV p):‖u‖^2=energy (fun i=>u i):=by rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))];simp [energy,Real.norm_eq_abs]
  refine ⟨wlo,kept_compact K z wp,fun u=>(centered_id K z u wp).1,?_⟩
  intro u;rw [normEq,(centered_id K z u wp).2]
  exact normalized_form (secondMom K z) (correl P) (firstMom K z) (fun v=>(spec v).1) ep es ab wlo wu close small _

/-- No frequency regularity, no population density, and no fourth moment.
A fixed bounded component of both true empirical parent laws has a fixed
positive centered covariance with exponentially high probability.
This supplies the local characteristic annulus used by the first-order theorem. -/
theorem third_moment_two_parent_covariance (p:ℕ)[NeZero p]{κ Λ M:ℝ}(kp:0<κ)(mp:0≤M):
    ∃K δ:ℝ,1≤K ∧ 0<δ ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 3 M→spectralBounds P κ Λ→
      ∃E:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (V p)))).real E≤meansCost n (Fintype.card (Term p)) δ (K^2) ∧
      ∀x:Rows n p,x∉E→covarianceCore K κ x ∧
        ∃E':Set (Fin n→Fin n),(EmpiricalProbability.resamplingLaw n).real E'≤meansCost n (Fintype.card (Term p)) δ (K^2) ∧
          ∀σ:Fin n→Fin n,σ∉E'→covarianceCore K κ (fun i=>x (σ i)):=by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let δ:=min (1/12:ℝ) (κ/(18*p))
  have dp:0<δ:=lt_min (by norm_num) (div_pos kp (by positivity))
  have d1:δ≤1/12:=min_le_left _ _
  have dκ:(18*(p:ℝ))*δ≤κ:=by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let K:=1+(p:ℝ)*M/δ
  have K1:1≤K:=by dsimp only [K];linarith [div_nonneg (mul_nonneg pp.le mp) dp.le]
  have kpos:0<K:=by linarith
  have cost:(p:ℝ)*M/K≤δ:=by
    rw [div_le_iff₀ kpos];dsimp only [K];field_simp [dp.ne'];nlinarith
  have Kδ:δ≤K^2:=by nlinarith only [sq_nonneg (K-1),K1,d1]
  refine ⟨K,δ,K1,dp,?_⟩
  intro n _ P std mom spec
  have ab:6*(p:ℝ)*(3*δ)≤κ:=by linarith only [dκ]
  have make (z:Rows n p)(good:∀t:Term p,|ravg (trimTerm K t) z-∫y,rawTerm t y ∂(P:Measure (V p))|≤2*δ+p*M/K):covarianceCore K κ z:=
    covariance_of_table P std spec (by positivity) (by linarith) ab z (fun t=>(good t).trans (by linarith))
  obtain ⟨E,b,rest⟩:=scatter_two P mom K1 dp Kδ n
  refine ⟨E,b,?_⟩
  intro x hx
  obtain ⟨orig,E',sz,next⟩:=rest x hx
  refine ⟨make x orig,E',?_,fun σ hs=>make _ (next σ hs)⟩
  rw [←label_product];exact sz

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.third_moment_two_parent_covariance
