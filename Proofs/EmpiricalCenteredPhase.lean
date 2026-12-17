import PolynomialBandShift
open MeasureTheory Real Finset MvPolynomial
open scoped BigOperators
noncomputable section
namespace SelfNormalized.PolynomialBandShift
open EmpiricalFrequency

def features {p k d}(F:Frame p k d)(i:Fin k)(x:V p):ℝ:=eval x (monomial (F.ex i) 1)
theorem expand_eval {p k d}(F:Frame p k d)(t:V k)(x:V p):
    eval x (polynomial F t)=∑i,t i*features F i x:=by
  unfold polynomial
  rw [map_sum];apply sum_congr rfl;intro i _
  rw [show monomial (F.ex i) (t i)=C (t i)*monomial (F.ex i) 1 by simp [C_mul_monomial],map_mul,eval_C];rfl

theorem matrix_action {p k d}(F:Frame p k d)(m:V p)(t:V k)(j:Fin k) :
    shiftFreq F m t j=∑i,t i*coeff (F.ex j) (shift m (monomial (F.ex i) 1)):=by
  change coeff _ (shift m (∑i,monomial _ _))=_
  rw [map_sum,coeff_sum];apply sum_congr rfl;intro i _
  rw [show monomial (F.ex i) (t i)=C (t i)*monomial (F.ex i) 1 by simp [C_mul_monomial],map_mul]
  simp only [shift,bind₁_C_right,coeff_C_mul]

/-- Simultaneously over every real centering vector in a bounded ball, the
nonconstant polynomial coefficients are changed by an invertible linear
map with bounded operator norm and inverse operator norm. -/
theorem bounded_distortion {p k d}(F:Frame p k d)(D:ℝ):
    ∃C:ℝ,1≤C ∧ ∀(m:V p),‖m‖≤D → ∀t:V k,‖shiftFreq F m t‖≤C*‖t‖ ∧
      ‖t‖≤C*‖shiftFreq F m t‖:=by
  classical
  have entry(i j:Fin k):∃B:ℝ,∀m:V p,‖m‖≤D →
      |coeff (F.ex j) (shift m (monomial (F.ex i) 1))|≤B:=by
    obtain ⟨B,hB⟩:=(isCompact_closedBall (0:V p) D).bddAbove_image
      (continuous_shift_coeff (monomial (F.ex i) 1) (F.ex j)).abs.continuousOn
    exact ⟨B,fun m hm=>hB ⟨m,by simpa [Metric.mem_closedBall] using hm,rfl⟩⟩
  choose B hB using entry
  let C:=1+∑i,∑j,|B i j|
  have C1:1≤C:=by dsimp [C];linarith [sum_nonneg (s:=univ) (fun i _=>sum_nonneg (s:=univ) (fun j _=>abs_nonneg (B i j)))]
  have go(m:V p)(hm:‖m‖≤D)(t:V k):‖shiftFreq F m t‖≤C*‖t‖:=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))).2
    intro j
    rw [Real.norm_eq_abs,matrix_action]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑i,‖t‖*∑s,|B i s|:=by
        apply sum_le_sum;intro i _
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm t i) ((hB i j m hm).trans ((le_abs_self _).trans
          (single_le_sum (fun s _=>abs_nonneg (B i s)) (mem_univ j)))) (abs_nonneg _) (norm_nonneg _)
      _≤_:=by rw [←mul_sum];dsimp only [C];nlinarith [norm_nonneg t]
  refine ⟨C,C1,fun m hm t=>⟨go m hm t,?_⟩⟩
  have h:=go (-m) (by simpa using hm) (shiftFreq F m t)
  rwa [inverse_freq] at h

theorem phase_recenter {p k d n}(F:Frame p k d)(x:Fin n→V p)(m:V p)(t:V k):
    ‖EmpiricalFrequency.average (liftedPhase (features F) t) (fun i=>x i+m)‖=
    ‖EmpiricalFrequency.average (liftedPhase (features F) (shiftFreq F m t)) x‖:=by
  let Q:=shift m (polynomial F t)
  let c:=coeff 0 Q
  have rep:=recover F Q ((shift_degree ..).trans (poly_degree ..))
  have val(y:V p):∑i,t i*features F i (y+m)=(∑i,shiftFreq F m t i*features F i y)+c:=by
    rw [←expand_eval,←expand_eval,←shift_eval]
    change eval y Q=eval y (polynomial F (projected F Q))+c
    conv_lhs=>rw [←rep,map_add,eval_C]
  let w:=Complex.exp ((c:ℂ)*Complex.I)
  have phase(y:V p):liftedPhase (features F) t (y+m)=liftedPhase (features F) (shiftFreq F m t) y*w:=by
    dsimp only [liftedPhase,w];rw [val];push_cast;rw [add_mul,Complex.exp_add]
  dsimp only [EmpiricalFrequency.average];simp_rw [phase];rw [←sum_mul,←mul_assoc,norm_mul,show ‖w‖=1 by exact Complex.norm_exp_ofReal_mul_I c,mul_one]
end SelfNormalized.PolynomialBandShift
#print axioms SelfNormalized.PolynomialBandShift.bounded_distortion
#print axioms SelfNormalized.PolynomialBandShift.phase_recenter
