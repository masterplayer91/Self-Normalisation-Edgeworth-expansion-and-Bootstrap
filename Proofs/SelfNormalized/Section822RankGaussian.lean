import SelfNormalized.Section822RankWindow

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



def terminalPrice (U η:ℝ):=exp (((1+exp 1)^U-1)*(-log (η/2)))

theorem partial_gaussian [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (rt:r≤t) (ru:rate n p≤1):
    |affinePartial (fun J=>upperIntersection A J t) (truncOrder (rate n p))-
      gaussianMaxCDF A t|≤terminalPrice U η*rate n p:=by
  let γ:=standardArray p
  letI:IsProbabilityMeasure γ:=Measure.pi.instIsProbabilityMeasure _
  let Y:=correlatedObservation A
  have ym(j):Measurable (fun g=>Y g j):=by unfold Y correlatedObservation;fun_prop
  let Q:=atoms γ (maskPattern univ Y t)
  have h:=trunc_order_price (positive_rate n p) ru
  have g:=affine_sieve Q (fun _=>measureReal_nonneg) (intersection Q) h.1
  have eq:intersection Q=(fun J=>upperIntersection A J t):=by
    funext J;rw [show Q=atoms γ _ from rfl,mask_atoms _ _ _ ym]
    simp only [maskMass,if_pos (subset_univ J)];rfl
  have emp:Q ∅=gaussianMaxCDF A t:=by
    rw [show Q ∅=_ from mask_atom_empty γ univ Y t]
    simp [maskCDF,gaussianMaxCDF,Y,γ]
  rw [emp,eq] at g
  simp only [sub_self,abs_zero,sum_const_zero,zero_add] at g
  rw [abs_sub_comm]
  apply g.trans
  rw [abs_of_nonneg (show 0≤affineLayer (fun J=>upperIntersection A J t)
    (truncOrder (rate n p)) by exact sum_nonneg fun _ _=>measureReal_nonneg)]
  have cg:η/2≤gaussianMaxCDF A t:=(Move.central_abs A ep cent).1.trans
    (measureReal_mono (fun g hg j=>(hg j).trans rt) (measure_ne_top γ _))
  refine (gaussian_terminal P A data fac up (half_pos ep) cg _).trans ?_
  rw [mul_comm (terminalPrice ..)]
  exact mul_le_mul_of_nonneg_right h.2 (exp_nonneg _)

theorem root_rate [NeZero n] [NeZero p]:
    √(logSize n p)^3/√n=rate n p:=by
  apply (sq_eq_sq₀ (by positivity) (positive_rate n p).le).mp
  rw [rate_squared,div_pow,←pow_mul,mul_comm 3, pow_mul,sq_sqrt
    (zero_le_one.trans (logSize_ge_one n p)),sq_sqrt (Nat.cast_nonneg _)]

end OrdinaryWildThreeHalves.EvenFit.One
