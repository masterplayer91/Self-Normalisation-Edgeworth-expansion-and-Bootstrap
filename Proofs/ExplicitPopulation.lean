import FirstCorrection
import PopulationFromRetained
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments MeasureTheory Real Finset PopulationAssembly ProjectionSummation RectangleSieve RetainedJoin PhysicalAssembly
open scoped BigOperators Matrix

def twoTermError {p}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(n:ℕ):ℝ:=
  sSup {r|∃ B:Set (Vec p),isRectangle B ∧ r=|rectangleMass P n B-gaussianBoundary A B 0-(sqrt n)⁻¹*firstCorrection P A B|}

theorem wSquared {n p:ℕ}(hp:0<p):(wScale n p)^2=(ell p)^3/(n:ℝ):=by
  have pos:0≤ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  rw [wScale,div_pow,sq_sqrt (Nat.cast_nonneg n)]
  congr 1
  calc ((ell p)^(3/2:ℝ))^2=(ell p)^((3/2:ℝ)*(2:ℕ)):=by rw [rpow_mul pos,rpow_natCast]
       _=(ell p)^(3:ℕ):=by rw [show (3/2:ℝ)*(2:ℕ)=(3:ℕ) by norm_num,rpow_natCast]

theorem rectangleMeas {p} {B:Set (Vec p)}(b:isRectangle B):MeasurableSet B:=by
  obtain ⟨I,h,rfl⟩:=b;simp only [Set.setOf_forall];apply MeasurableSet.iInter
  intro j;exact (measurable_pi_apply _) (h j).measurableSet

/-- The uniform, literal displayed Theorem 2.1 follows from the retained sampling
obligation with no missing identification of the population approximant and
no extra geometry or coefficient estimates. -/
theorem explicitGeneralOfSampling {q M κ K bC ρ:ℝ}(q3:3≤q)(q4:q≤4)(hM:0≤M)(kp:0<κ)(Kp:0<K)
    (sampling:Sampling false 2 q M κ K bC ρ):
    ∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ bC ρ→
    twoTermError P A n≤C*((ell p)^3/n+tailScale n p q*(logCut (tailScale n p q+(ell p)^3/n))^(q+1)):=by
  obtain ⟨C,Cstar,cp,sp,H⟩:=from_retained (by simp) (s:=2) (by decide) (by norm_num;exact q3)
    (by norm_num;exact q4) hM kp Kp sampling
  refine ⟨C,Cstar,cp,sp,?_⟩
  intro n p hn hp P A std mom spec fac gap
  apply csSup_le
  · refine ⟨_,Set.univ,?_,rfl⟩;exact ⟨fun _=>Set.univ,fun _=>inferInstance,by ext x;simp⟩
  · intro r m;obtain ⟨B,rect,rfl⟩:=m
    have u:=H n p hn hp P A std mom spec fac gap (by intro t;cases t) B rect
    rw [explicitTwoTerms P A B n kp Kp q3 mom std spec fac (rectangleMeas rect)] at u
    simpa only [scaleA,Bool.false_eq_true,if_false,wSquared hp,targetRate,sub_add_eq_sub_sub] using u

theorem explicitZeroOfSampling {q M κ K bC ρ:ℝ}(q3:3≤q)(q4:q≤4)(hM:0≤M)(kp:0<κ)(Kp:0<K)
    (sampling:Sampling true 2 q M κ K bC ρ):
    ∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ bC ρ→(∀i j l,third P i j l=0)→
    twoTermError P A n≤C*(tailScale n p q*(logCut (tailScale n p q))^(q+1)):=by
  obtain ⟨C,Cstar,cp,sp,H⟩:=two_term_zero q3 q4 hM kp Kp sampling
  refine ⟨C,Cstar,cp,sp,?_⟩
  intro n p hn hp P A std mom spec fac gap zero
  apply csSup_le
  · refine ⟨_,Set.univ,?_,rfl⟩;exact ⟨fun _=>Set.univ,fun _=>inferInstance,by ext x;simp⟩
  · intro r m;obtain ⟨B,rect,rfl⟩:=m
    simpa [firstCorrection,zero] using H n p hn hp P A std mom spec fac gap zero B rect

end SelfNormalized.RowCoefficient
