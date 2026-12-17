import PopulationCompact
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir.PopulationCore
open Experiments Specification EmpiricalOrdinary PolynomialBandShift
theorem centered_covariance_core (p:ℕ)[NeZero p]{κ Λ M:ℝ}(kp:0<κ)(mp:0≤M):
    ∃K:ℝ,1≤K ∧ ∀P:RowLaw p,(∀i,(∫x:V p,x i ∂(P:Measure (V p)))=0)→momentBound P 3 M→spectralBounds P κ Λ→
      1/2≤keptAmp K P ∧ (∀ᵐ y ∂stdKeptLaw K P,‖y‖≤sqrt p*(2*K)) ∧
      (∀u:EV p,∫y,⟪y,u⟫ ∂stdKeptLaw K P=0) ∧
      (∀u:EV p,κ/2*‖u‖^2≤∫y,(⟪y,u⟫)^2 ∂stdKeptLaw K P):=by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let e:=min (1/4:ℝ) (κ/(6*p))
  have ep:0<e:=lt_min (by norm_num) (div_pos kp (by positivity))
  have e1:e≤1/4:=min_le_left _ _
  have eκ:6*(p:ℝ)*e≤κ:=by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let K:=1+(p:ℝ)*M/e
  have K1:1≤K:=by dsimp only [K];linarith [div_nonneg (mul_nonneg pp.le mp) ep.le]
  have kpos:0<K:=by linarith
  have cost:(p:ℝ)*M/K≤e:=by
    rw [div_le_iff₀ kpos];dsimp only [K];field_simp [ep.ne'];nlinarith
  refine ⟨K,K1,?_⟩
  intro P std mom spec
  letI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  have q(t:Term p):|(∫x,trimTerm K t x ∂(P:Measure (V p)))-(∫x,rawTerm t x ∂(P:Measure (V p)))|≤e:=(pop_trim P mom K1 t).trans cost
  have amp:|keptAmp K P-1|≤e:=by
    rw [amp_formula];simpa [rawTerm,factor] using q (none,none)
  have wlo:1/2≤keptAmp K P:=by linarith [(abs_le.mp amp).1]
  have wp:0<keptAmp K P:=by linarith
  have wu:keptAmp K P≤1:=(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have small(j:Fin p):|firstMom K P j|≤e:=by simpa [rawTerm,factor,std j,firstMom] using q (none,some j)
  have close(i j:Fin p):|secondMom K P i j-correl P i j|≤e:=q (some i,some j)
  have normEq(u:EV p):‖u‖^2=energy (fun i=>u i):=by rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))];simp [energy,Real.norm_eq_abs]
  refine ⟨wlo,kept_compact K P wp,fun u=>(centered_id K P u wp).1,?_⟩
  intro u;rw [normEq,(centered_id K P u wp).2]
  exact normalized_form (secondMom K P) (correl P) (firstMom K P) (fun v=>(spec v).1) ep.le (by linarith) eκ wlo wu close small _

end SelfNormalized.EmpiricalReservoir.PopulationCore
namespace SelfNormalized.EmpiricalReservoir
variable {Ω A:Type*}[MeasurableSpace Ω][MeasurableSpace A]
/-- Pull a retained component back through any generating map, without an
injectivity or absolute-continuity requirement. -/
theorem conditional_map (μ:Measure Ω)[IsProbabilityMeasure μ](P:Measure A)[IsProbabilityMeasure P]
    (g:Ω→A)(gm:Measurable g)(mp:μ.map g=P)(S:Set A)(ms:MeasurableSet S):
    (conditional μ (g⁻¹'S)).map g=conditional P S:=by
  have eq:μ (g⁻¹'S)=P S:=by rw [←mp,Measure.map_apply gm ms]
  unfold conditional
  by_cases z:P S=0
  · simp only [eq,z,↓reduceIte];exact mp
  · simp only [eq,z,↓reduceIte]
    rw [Measure.map_smul,←Measure.restrict_map gm ms,mp]

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.PopulationCore.centered_covariance_core
#print axioms SelfNormalized.EmpiricalReservoir.conditional_map
