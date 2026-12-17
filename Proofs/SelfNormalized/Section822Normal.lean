import SelfNormalized.Section822Blur
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)
variable {Y:ℝ}
variable {Ω:Type*} [MeasurableSpace Ω]

theorem normal_eq (A:Fin k→Vec p) {v:ℝ≥0} (vp:v≠0) (q:Vec k) :
    normalOrthant A v q=blurred (fitStd p) Set.univ (fitFactor A) v q := by
  have xm:Measurable (fitFactor A):=by unfold fitFactor;fun_prop
  rw [←blur_eq _ MeasurableSet.univ xm vp,Set.indicator_univ];rfl

def reference (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p) (s:ℝ) :=
  WildOrthantGeometry.gaussianOrthantMass ((blockPopulation P J)⁻¹:Matrix (Fin k) (Fin k) ℝ) (flatCut s)

theorem ref_eq (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (J:Fin k↪Fin p)
    (A:Fin k→Vec p) (fac:∀j l,(∑i,A j i*A l i)=pop J P j l) (s:ℝ) :
    reference P J s = (fitStd p).real {z|∀j,s≤fitFactor A z j} := by
  let B:Matrix (Fin k) (Fin p) ℝ:=A
  have e:B*B.transpose=blockPopulation P J:=by ext j l;exact fac j l
  rw [reference,←gaussian_factor_precision B _ e (population_block_inverse_spectrum P data kp up J).1,
      map_measureReal_apply (measurable_factor B) (WildOrthantGeometry.orthant_meas _)]
  rfl

theorem gaussian_bracket (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (J:Fin k↪Fin p)
    (A:Fin k→Vec p) (fac:∀j l,(∑i,A j i*A l i)=pop J P j l) (s:ℝ)
    {v:ℝ≥0} (vp:v≠0) {d:ℝ} (dn:0≤d) :
    reference P J (s+2*d) ≤ normalOrthant A v (flatCut (s+d))+noiseCost k v d ∧
    normalOrthant A v (flatCut (s-d))-noiseCost k v d ≤ reference P J (s-2*d) := by
  have b:= (blur_sandwich (fitStd p) Set.univ (fitFactor A) vp dn (s+2*d)).2
  have l:= (blur_sandwich (fitStd p) Set.univ (fitFactor A) vp dn (s-2*d)).1
  rw [Set.univ_inter,show s+2*d-d=s+d by ring] at b
  rw [Set.univ_inter,show s-2*d+d=s-d by ring] at l
  rw [normal_eq A vp,normal_eq A vp,ref_eq data kp up J A fac,ref_eq data kp up J A fac]
  exact ⟨b,l.trans (measureReal_mono fun _ h j=>(h j).le)⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
