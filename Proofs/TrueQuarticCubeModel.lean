import QuarticParentTransfer
import RawCubeMomentBudget
import LiftGapFrame
open MeasureTheory Real Set Finset
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalCube EmpiricalCalibration PolynomialBandShift
open EmpiricalFrequency (liftedPhase)

/-- A pointwise bounded representative of the row vector under its actual
law; conditioning at subsequent empirical levels still uses the same law. -/
def capRow {p:ℕ}(u:ℝ)(x:Vec p):Vec p:=if ‖x‖≤u then x else 0
theorem measurable_capRow {p:ℕ}(u:ℝ):Measurable (capRow (p:=p) u):=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const) measurable_id measurable_const

/-- Every bounded standardized population satisfying the original degree-two
gap supplies the physical fixed-trial cube model. The frequency window can
be enlarged arbitrarily, and beta is explicitly bounded by 8(1+pM)/n. -/
theorem true_quartic_model {p n q:ℕ}[NeZero p][NeZero n](Q:RowLaw p)
    {D M κ K b ρ:ℝ}(dp:0≤D)(kp:0<κ)(bp:0≤b)(F:Frame p q 2)
    (std:standardRows Q)(mom:momentBound Q 4 M)(sp:spectralBounds Q κ K)
    (g:liftGap Q 2 b ρ)(cap:∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤D*sqrt n):
    let X:=capRow (p:=p) (D*sqrt n);let μ:Measure (Vec p):=Q
    ∃(A:Matrix (Fin p) (Fin p) ℝ)(β:ℝ),μ.map X=μ ∧ A*A.transpose=correl Q ∧
      β≤8*(1+p*M)/(n:ℝ) ∧
      (∀G:ℝ,∀t∈band b G,‖∫x,liftedPhase (fun i y=>features F i (X y)) t x ∂μ‖≤ρ) ∧
      RawTrialModel (n:=n) μ X (fun x=>1+‖X x‖) A F (1+D) (2+2*p) 1 b ρ κ K β:=by
  intro X μ
  haveI:IsProbabilityMeasure μ:=Q.2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have xm:Measurable X:=measurable_capRow _
  have eq:X=ᵐ[μ]id:=by filter_upwards [cap] with x cx;simp [X,capRow,cx]
  have mapid:μ.map X=μ:=by rw [Measure.map_congr eq,Measure.map_id]
  have supp(x):(sqrt (n:ℝ))⁻¹*‖X x‖≤D:=by
    dsimp only [X,capRow];split
    · rename_i hx;exact (mul_le_mul_of_nonneg_left hx (inv_pos.mpr rp).le).trans_eq (by field_simp)
    · simpa using dp
  have hmean (j):(∫x,X x j ∂μ)=0:=(integral_congr_ae (eq.mono (fun _ v=>congrFun v j))).trans (std j).1
  obtain ⟨A,fa⟩:=population_factor Q kp.le sp
  have hcov(i j):(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j:=by
    rw [fa];apply integral_congr_ae;filter_upwards [eq] with x hx;rw [hx];rfl
  have dA(i):(A*A.transpose) i i=1:=by rw [fa];exact (std i).2
  have sA(w:V p):κ*rowEnergy w≤GaussianOrthant.bil (A*A.transpose) w w ∧ GaussianOrthant.bil (A*A.transpose) w w≤K*rowEnergy w:=by
    rw [fa];simpa only [rowEnergy,GaussianOrthant.bil,←mul_assoc] using sp w
  have win(G:ℝ)(t:V q)(ht:t∈band b G):‖∫x,liftedPhase (fun i y=>features F i (X y)) t x ∂μ‖≤ρ:=by
    have e:(∫x,liftedPhase (fun i y=>features F i (X y)) t x ∂μ)=PolynomialJitter.cf F μ t:=by
      apply integral_congr_ae;filter_upwards [eq] with x hx
      change PolynomialJitter.ph F t (X x)=PolynomialJitter.ph F t x
      exact congrArg (PolynomialJitter.ph F t) hx
    rw [e];exact EmpiricalTube.liftGap_frame F Q bp g t ht.1
  have m4:(∫x,‖X x‖^4 ∂μ)≤p*M:=by
    have e:(∫x,‖X x‖^4 ∂μ)=(∫x:Vec p,‖x‖^4 ∂μ):=integral_congr_ae (eq.mono (fun x hx=>congrArg (fun v:Vec p=>‖v‖^4) hx))
    rw [e];simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using (norm_moment Q (q:=4) (by norm_num) mom).2
  refine ⟨A,8*(1+∫x,‖X x‖^4 ∂μ)/(n:ℝ),mapid,fa,by gcongr,win,?_⟩
  exact quartic_trial_model (NeZero.pos n) μ X A F xm supp hmean hcov dA sA (win _)
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.true_quartic_model
