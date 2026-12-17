import ConditionalLinearClosed
import RawTrialModel
open MeasureTheory Real Set Finset MvPolynomial
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift EmpiricalTwoBands EmpiricalFrequency PolynomialJitter EmpiricalTube TrueBoundedComponent EmpiricalRankEvents EmpiricalMoments
variable {p k d n:ℕ}[NeZero n]
theorem feature_units (F:Frame p k d)(d₀:Vec p)(i:Fin k)(x:Vec p):
    features F i (units d₀ x)=features F i d₀*features F i x:=by
  have m(y:Vec p):features F i y=∏j,(y j)^(F.ex i j):=by rw [features,eval_monomial,one_mul];exact Finsupp.prod_fintype _ _ (fun _=>pow_zero _)
  simp only [m,units,mul_pow,prod_mul_distrib]

theorem feature_unit_inv (F:Frame p k d)(d₀:Vec p)(nz:∀j,d₀ j≠0)(i:Fin k):
    features F i (fun j=>(d₀ j)⁻¹)*features F i d₀=1:=by
  rw [←feature_units]
  have one:units (fun j=>(d₀ j)⁻¹) d₀=fun _=>1:=by ext j;exact inv_mul_cancel₀ (nz _)
  rw [one,features,eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun j=>pow_zero _)];simp

def unitFreq (F:Frame p k d)(d₀:Vec p)(t:Vec k):Vec k:=fun i=>t i*features F i d₀

theorem distort_units (F:Frame p k d):
    ∃C:ℝ,1≤C ∧ ∀d₀:Vec p,(∀j,1/2≤d₀ j ∧ d₀ j≤2)→∀t:Vec k,
      ‖unitFreq F d₀ t‖≤C*‖t‖ ∧ ‖t‖≤C*‖unitFreq F d₀ t‖:=by
  obtain ⟨U,up,bound⟩:=bounded_features F 2
  let C:=1+U
  have cp:0≤C:=by dsimp only [C];linarith
  refine ⟨C,by dsimp only [C];linarith,?_⟩
  intro D bd t
  let D':Vec p:=fun j=>(D j)⁻¹
  have dp(j):0<D j:=by linarith only [(bd j).1]
  have d2:‖D‖≤2:=(pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun j=>by simpa only [Real.norm_eq_abs,abs_of_pos (dp j)] using (bd j).2)
  have d2':‖D'‖≤2:=by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2;intro j
    change |(D j)⁻¹|≤2;rw [abs_of_pos (inv_pos.mpr (dp j)),inv_eq_one_div,div_le_iff₀ (dp j)];linarith only [(bd j).1]
  have go(v:Vec p)(v2:‖v‖≤2)(t:Vec k):‖unitFreq F v t‖≤C*‖t‖:=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg cp (norm_nonneg _))).2;intro j
    change |t j*features F j v|≤_;rw [abs_mul,mul_comm C]
    exact mul_le_mul (norm_le_pi_norm t j) ((bound v v2 j).trans (by dsimp only [C];linarith)) (abs_nonneg _) (norm_nonneg _)
  have rev:unitFreq F D' (unitFreq F D t)=t:=by
    ext j;change t j*features F j D*features F j D'=t j
    rw [mul_assoc,mul_comm (features F j D),feature_unit_inv F D (fun j=>(dp j).ne'),mul_one]
  exact ⟨go D d2 t,by simpa only [rev] using go D' d2' (unitFreq F D t)⟩

theorem norm_phase_units (F:Frame p k d)(x:Rows n p)(D:Vec p)(t:Vec k):
    ‖∫i,liftedPhase (fun j v=>features F j (units D (centered x v))) t i ∂indexLaw n‖=
    ‖cf F (fitted x) (unitFreq F D t)‖:=by
  unfold cf fitted
  rw [integral_map (measurable_of_finite _).aemeasurable (cont_phase ..).measurable.aestronglyMeasurable]
  apply congrArg norm;apply integral_congr_ae;filter_upwards with i
  unfold ph liftedPhase;congr 3
  apply sum_congr rfl;intro j _;change t j * features F j (units D (centered x i)) = _;rw [feature_units];dsimp only [unitFreq];ring

/-- Coordinate scaling and its inverse are uniformly controlled on
[1/2,2]^p, including all quadratic cross features simultaneously. -/
theorem fitted_window (F:Frame p k d):
    ∃U:ℝ,1≤U ∧ ∀{n:ℕ}[NeZero n](x:Rows n p)(D:Vec p){K W b R ρ e:ℝ},
      (∀j,1/2≤D j ∧ D j≤2)→goodSample F K W b R ρ e x→e≤1→‖centerShift x‖≤W→
      ∀t∈band (U*b) (R/U),
      ‖∫i,liftedPhase (fun j y=>features F j (units D (centered x y))) t i ∂indexLaw n‖≤ρ+e:=by
  obtain ⟨U,u1,distort⟩:=distort_units F
  refine ⟨U,u1,?_⟩
  intro n _ x D K W b R ρ e dd good es cw t ht
  have pos:0<U:=by linarith
  obtain ⟨lo,hi⟩:=distort D dd t
  rw [norm_phase_units];apply whole_band F x good es cw
  refine ⟨le_of_mul_le_mul_left (ht.1.trans hi) pos,lo.trans ?_⟩
  rw [mul_comm];exact (le_div_iff₀ pos).mp ht.2
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.fitted_window
