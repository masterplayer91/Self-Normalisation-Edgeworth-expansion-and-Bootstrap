import OperatorFitInverse
import ParameterSlices
open Real Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
variable {E Θ:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup Θ][NormedSpace ℝ Θ]
def OperatorCert (g:E×Θ→E)(r:ℕ)(δ:ℝ):Prop:=
   ∃K:Θ→(E→L[ℝ]E)→ℝ→E→E,(∀t B e,ContDiff ℝ r (K t B e)) ∧
      (∀t B,‖B‖≤1→∀e,|e|≤δ→∀x,K t B e x=g (x+e • B (K t B e x),t)) ∧
      (∀t B,‖B‖≤1→∀e,|e|≤δ→∀x,K t B e (x-e • B (g (x,t)))=g (x,t)) ∧
      ∀j≤r,∃C:ℝ,∀t B e x,‖iteratedFDeriv ℝ j (K t B e) x‖≤C
theorem operator_cert_from_fit [FiniteDimensional ℝ E][CompleteSpace E][FiniteDimensional ℝ Θ][CompleteSpace Θ]
    {r:ℕ}(rp:1≤r)(g:E×Θ→E)(gd:ContDiff ℝ r g)(M R:ℝ)(M0:0≤M)(bound:∀z,‖g z‖≤M)(cut:∀z,R<‖z‖→g z=0):
    ∃δ:ℝ,0<δ ∧ OperatorCert g r δ:=operator_fit_inverse rp g gd M R M0 bound cut
theorem OperatorCert.lower {r k:ℕ}{δ:ℝ}{g:E×Θ→E}(reg:OperatorCert g r δ)(lo:k≤r):OperatorCert g k δ:=by
  obtain ⟨K,s,f,b,j⟩:=reg
  exact ⟨K,fun t B e=>(s t B e).of_le (by exact_mod_cast lo),f,b,fun l lk=>j l (lk.trans lo)⟩

/-- Coordinate conjugation acts on deterministic fitted parameters without
altering the allowed spatial scales or introducing a covariance assumption. -/
theorem OperatorCert.scale {r:ℕ}{δ:ℝ}{g:E×Θ→E}(reg:OperatorCert g r δ)(c:ℝ)(cp:0<c):
    OperatorCert (fun z:E×Θ=>c • g (c⁻¹ • z)) r δ:=by
  obtain ⟨W,sc,fix,back,jets⟩:=reg
  let K:=fun (t:Θ)(B:E→L[ℝ]E)(e:ℝ)(x:E)=>c • W (c⁻¹ • t) B e (c⁻¹ • x)
  have regK(t B e):ContDiff ℝ r (K t B e):=contDiff_const.smul ((sc _ B e).comp (contDiff_const.smul contDiff_id))
  have normalize(v:E):c⁻¹ • (c • v)=v:=by simp [smul_smul,cp.ne']
  refine ⟨K,regK,?_,?_,?_⟩
  · intro t B bn e ep x
    apply congrArg (fun v:E=>c • v) ((fix _ B bn e ep (c⁻¹ • x)).trans ?_)
    congr 1
    change (c⁻¹ • x+e • B (W _ B e (c⁻¹ • x)),c⁻¹ • t)=(c⁻¹ • (x+e • B (K t B e x)),c⁻¹ • t)
    simp [K,smul_add,map_smul,smul_smul,cp.ne',mul_left_comm]
  · intro t B bn e ep x
    change c • W (c⁻¹ • t) B e (c⁻¹ • (x - e • B (c • g (c⁻¹ • (x,t)))))=_
    rw [smul_sub,map_smul]
    have eq(z:E):c⁻¹ • (e • (c • z))=e • z:=by simp [smul_smul,cp.ne',mul_left_comm]
    rw [eq];exact congrArg (fun z:E=>c • z) (back (c⁻¹ • t) B bn e ep (c⁻¹ • x))
  · intro j jr;obtain ⟨C,bc⟩:=jets j jr
    let A:E→L[ℝ]E:=c⁻¹ • ContinuousLinearMap.id ℝ E
    let P:E→L[ℝ]E:=c • ContinuousLinearMap.id ℝ E
    refine ⟨‖P‖*(C*‖A‖^j),?_⟩
    intro t B e x
    let V:=W (c⁻¹ • t) B e
    have vsm:=sc (c⁻¹ • t) B e
    change ‖iteratedFDeriv ℝ j (P ∘ (V ∘ A)) x‖≤_
    rw [P.iteratedFDeriv_comp_left (vsm.comp A.contDiff).contDiffAt (by exact_mod_cast jr)]
    apply (P.norm_compContinuousMultilinearMap_le _).trans;apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [A.iteratedFDeriv_comp_right vsm x (by exact_mod_cast jr)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (bc _ B e _) (by positivity)
end SelfNormalized.EmpiricalOrdinary.AnyBand
