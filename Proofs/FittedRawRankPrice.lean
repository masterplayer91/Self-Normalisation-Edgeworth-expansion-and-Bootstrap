import QuantileCubicRate
import ActualDoubleCubic
import GenuineFittedCube
open MeasureTheory Real Set Metric Finset
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalGaussian OrdinaryCLT OperatorCylinder EmpiricalEndpoint EmpiricalCalibration EmpiricalReservoir
/-- Native small-price absorption. A signed parent expansion of order β gives
a quantile expansion of the same order, uniformly even for discrete parents. -/
theorem actual_cutoff_budget (p:ℕ){κ K η J:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(jp:0≤J):
    ∃δ C:ℝ,0<δ ∧ 0<C ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1))(d:Vec (p+1))(dp:∀j,0<d j),
    ∀(S:Entries (p+1))(T:Tensor3 (p+1)){β:ℝ},0<β→β≤δ→‖T‖^2≤β→
    (∀a∈Icc η (1-η),(S,a)∈spectralClass (p+1) κ K (η/2) 1)→
    (∀b∈Icc (η/2) (1-η/2),
    |(Measure.pi (fun _:Fin n=>(standardizedFitted x d:Measure (Vec (p+1))))).real
        {y|maximum .upper y≤upperScatterRadius (S,b)}-(b+rawCubic ((S,b),T))|≤J*β)→
    ∀a∈Icc η (1-η),|cutoff empirical .upper x a-
      (upperScatterRadius (S,a)+quantCubic ((S,a),T))|≤C*β:=by
  obtain ⟨z,H,zp,hp,use⟩:=actual_raw_cutoff p kp Kp (half_pos ep) (show η/2≤1/2 by linarith only [eu])
  let j:=1+J
  have jj:0<j:=by dsimp [j];linarith
  let δ:=min (z/(2*j)) ((z/2)^2)
  refine ⟨δ,H*(j+1),lt_min (by positivity) (by positivity),by positivity,?_⟩
  intro n _ x d dp S T β bp small sq cls signed a ac
  have b1:β≤z/(2*j):=small.trans (min_le_left ..)
  have b2:‖T‖^2≤(z/2)^2:=sq.trans (small.trans (min_le_right ..))
  have v:j*β≤z/2:=by
    apply (le_div_iff₀ (by norm_num:(0:ℝ)<2)).2
    rw [show j*β*2=β*(2*j) by ring];exact (le_div_iff₀ (by positivity)).mp b1
  have b:‖T‖≤z/2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp b2
  have err(b)(bc:b∈Icc (η/2) (1-η/2)):= (signed b bc).trans (mul_le_mul_of_nonneg_right (show J≤j by dsimp [j];linarith) bp.le)
  have out:=use x d dp S T a (j*β) (cls a ac) (by rwa [show 2*(η/2)=η by ring])
    (mul_pos jj bp) ((add_le_add v b).trans_eq (by ring)) err
  apply out.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add_left sq (j*β)) hp.le).trans_eq (by ring)

/-- When the price is the observed parent fourth moment, the squared joint
skewness charge is automatic and the fitted correlation belongs to the compact
spectral class. The result is at the true resampling cutoff. -/
theorem empirical_parent_cutoff (p:ℕ){κ K η J:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(jp:0≤J):
    ∃δ C:ℝ,0<δ ∧ 0<C ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1)){M:ℝ},0≤M→
    let P:=cubeParent x;let β:=parentPrice (p+1) n M
    standardRows P→momentBound P 4 M→spectralBounds P κ K→(∀j,0<varianceScale x j)→β≤δ→
    (∀b∈Icc (η/2) (1-η/2),
    |(Measure.pi (fun _:Fin n=>(P:Measure (Vec (p+1))))).real
      {y|maximum .upper y≤upperScatterRadius (correl P,b)}-(b+rawCubic (parentFit (n:=n) P b))|≤J*β)→
    ∀a∈Icc η (1-η),|cutoff empirical .upper x a-
      (upperScatterRadius (correl P,a)+quantCubic (parentFit (n:=n) P a))|≤C*β:=by
  obtain ⟨δ,C,dg,cg,use⟩:=actual_cutoff_budget p kp Kp ep eu jp
  refine ⟨δ,C,dg,cg,?_⟩
  intro n _ x M mp P β std mom spec sc small signed
  have bp:0<β:=by
    dsimp only [β,parentPrice]
    have nn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    positivity
  exact use x _ sc (correl P) _ bp small (scaled_skew_budget P std mom)
    (fun a ac=>center_spectral_class P std (three_of_four P mom) spec (half_pos ep)
      ⟨by linarith only [ac.1,ep],by linarith only [ac.2,ep]⟩) signed

/-- The label-law representation of the genuine normalized empirical rows
holds simultaneously at all trial values, preserving all ties. -/
theorem standardized_upper_labels {p n:ℕ}[NeZero n][NeZero p](x:Rows n p)(t:ℝ):
    (Measure.pi (fun _:Fin n=>(cubeParent x:Measure (Vec p)))).real {z|maximum .upper z≤t}=
    (Measure.pi (fun _:Fin n=>EmpiricalTwoBands.indexLaw n)).real
        {z|maximum .upper (fun i=>cubeRows x (z i))≤t}:=by
  let data:=fun z:Fin n→Fin n=>fun i=>cubeRows x (z i)
  have mp:MeasurePreserving data (Measure.pi (fun _:Fin n=>EmpiricalTwoBands.indexLaw n))
    (Measure.pi (fun _:Fin n=>(cubeParent x:Measure (Vec p)))):=
    measurePreserving_pi _ _ (f:=fun _:Fin n=>cubeRows x) (fun _=>⟨measurable_of_finite _,rfl⟩)
  let ms:=measurableSet_le (EmpiricalRankEvents.maximum_measurable (n:=n) (p:=p) .upper) (measurable_const (a:=t))
  exact (mp.measureReal_preimage ms.nullMeasurableSet).symm
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.empirical_parent_cutoff
#print axioms SelfNormalized.EmpiricalPrice.standardized_upper_labels
