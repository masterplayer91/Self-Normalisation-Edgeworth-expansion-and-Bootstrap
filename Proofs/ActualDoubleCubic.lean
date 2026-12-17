import ActualTwoLevels
import ConditionalSkewBudget
import DoubleUpperCutoff
import OneSidedLevelJets
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCalibration EmpiricalRankEvents EmpiricalReservoir OrdinaryCLT
abbrev cubeParent {p n:ℕ}[NeZero n](x:Rows n p):RowLaw p:=standardizedFitted x (varianceScale x)
def parentFit {p n:ℕ}(P:RowLaw p)(a:ℝ):FitState p:=((correl P,a),(sqrt (n:ℝ))⁻¹ • parentThird P)
def parentPrice (p n:ℕ)(M:ℝ):ℝ:=(1+p*M)/(n:ℝ)

/-- At the true fitted empirical parent: uniform signed ordinary coverage
and the raw conditional quantile formula imply the calibrated cutoff with
the actual double Cornish--Fisher coefficient, including finite table ties.
All constants are independent of the fitted fourth moment. -/
theorem actual_double_cubic (p:ℕ){η κ K J:ℝ}(ep:0<η)(eu:η≤1/2)(kp:0<κ)(Kp:0<K)(jn:0≤J):
    ∃δ V:ℝ,0<δ ∧ 0<V ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1)){M:ℝ},0≤M→
    let P:=cubeParent x;let ε:=parentPrice (p+1) n M
    standardRows P→momentBound P 4 M→spectralBounds P κ K→(∀j,0<varianceScale x j)→ε≤δ→
    (∀u∈Icc (η/2) (1-η/2),|coverage P (empiricalSingle (n:=n) .upper) u-(u+biasCubic (parentFit (n:=n) P u))|≤J*ε)→
    (∀u∈Icc (η/2) (1-η/2),|cutoff empirical .upper x u-(upperScatterRadius (correl P,u)+quantCubic (parentFit (n:=n) P u))|≤J*ε)→
    ∀a∈Icc η (1-η),|cutoff empirical .upper x (calibratedLevel empirical .upper x η a)-
      (upperScatterRadius (correl P,a)+doubleCubic (parentFit (n:=n) P a))|≤V*ε:=by
  have e2:0<η/2:=half_pos ep
  have l2:η/2≤1/2:=by linarith only [eu]
  obtain ⟨r,Q,rp,qn,tan⟩:=uniform_level_tangent p (B:=1) kp Kp e2 l2
  obtain ⟨C,cp,bo⟩:=cubic_level_control (p:=p) kp Kp e2 l2 .bias
  obtain ⟨D,dp,co⟩:=cubic_level_control (p:=p) kp Kp e2 l2 .quant
  let E:=C+D
  obtain ⟨δ,V,δp,vp,use⟩:=calibrated_cutoff_expansion rp ep eu (show 0≤E from add_nonneg cp.le dp.le) jn qn
  refine ⟨δ,V,δp,vp,?_⟩
  intro n inst x M mp P ε st mom spec scale small coverageB raw a ac
  let T:Tensor3 (p+1):=(sqrt (n:ℝ))⁻¹ • parentThird P
  let R:=correl P
  have aI:a∈Icc (η/2) (1-η/2):=by constructor <;> linarith only [ac.1,ac.2,ep]
  have reg:(R,a)∈spectralClass (p+1) κ K (η/2) 1:=
    center_spectral_class P st (three_of_four P mom) spec e2 aI
  have en:0<ε:=by
    dsimp only [ε,parentPrice]
    have n0:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    positivity
  let B:=fun u=>biasCubic (parentFit (n:=n) P u)
  let J₀:=fun u=>quantCubic (parentFit (n:=n) P u)
  let f:=(fittedDensity (R,a))⁻¹
  have sb:‖T‖^2≤ε:=scaled_skew_budget P st mom
  have eb:C≤E:=by dsimp only [E];linarith only [dp]
  have ed:D≤E:=by dsimp only [E];linarith only [cp]
  have fitted(u:ℝ)(uI:u∈Icc (η/2) (1-η/2)):outerCoverage empirical .upper x u =
      coverage P (empiricalSingle (n:=n) .upper) u:=
    outer_coverage_exact x _ scale (e2.trans_le uI.1) (by linarith only [ep,uI.2])
  have h:=use x .upper ac (norm_nonneg T) en sb small (tan R a reg).1
    (fun u=>upperScatterRadius (R,u)) B J₀
    (((bo R T a a reg aI).1).trans (mul_le_mul_of_nonneg_right eb (norm_nonneg T)))
    (fun u ui=>((bo R T a u reg ui).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right eb (norm_nonneg T)) (abs_nonneg _)))
    (fun u ui=>((co R T a u reg ui).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ed (norm_nonneg T)) (abs_nonneg _))) ?_
    (fun u uI=>by rw [fitted u uI];exact coverageB u uI) raw
  · have eq:quantCubic (parentFit (n:=n) P a)-(fittedDensity (R,a))⁻¹*biasCubic (parentFit (n:=n) P a)=
          doubleCubic (parentFit (n:=n) P a):=by unfold doubleCubic;rw [div_eq_inv_mul];rfl
    change |_-(_+quantCubic (parentFit (n:=n) P a)-(fittedDensity (R,a))⁻¹*biasCubic (parentFit (n:=n) P a))|≤_ at h
    rwa [add_sub_assoc,eq] at h
  · intro u ui close
    have z:=(tan R a reg).2 (u-a) close
    rw [show a+(u-a)=u by ring,div_eq_inv_mul] at z;exact z
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.actual_double_cubic
