import SelfNormalized.Section840Band
import SelfNormalized.Section840GShift
import SelfNormalized.Section840SignedTarget
import SelfNormalized.Section839PopulationDensity
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open Motion Section811
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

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

theorem reference_shift (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (J:Fin k↪Fin p)
    {s d:ℝ} (dn:0≤d) (sm:2*d≤(1+|s|)/2) (md:movement k κ U s d≤1) :
    ∀t:ℝ,|t-s|≤2*d →
    |reference P J t - reference P J s| ≤ 2*movement k κ U s d*reference P J s := by
  intro t h
  have sp:=(population_block_inverse_spectrum P data kp up J).2.2.2
  have g:=WildOrthantGeometry.gaussian_orthant_relative_shift
    ((blockPopulation P J)⁻¹:Matrix (Fin k) (Fin k) ℝ)
    (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le)
    (fun z=>(sp z).1) (fun z=>(sp z).2) (flatCut s) (flatCut (t-s))
    (abs_nonneg s) (show 0≤2*d by positivity) (fun _=>le_rfl) (fun _=>h) sm md
  rw [show flatCut (k:=k) s+flatCut (t-s)=flatCut t by
    funext j;change s+(t-s)=t;ring] at g
  exact g


theorem band_mass (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (J:Fin k↪Fin p)
    (A:Fin k→Vec p) (fac:∀j l,(∑i,A j i*A l i)=pop J P j l)
    {s d:ℝ} (dn:0≤d) (sm:2*d≤(1+|s|)/2) (md:movement k κ U s d≤1):
    (fitStd p).real (band (fitFactor A) s d)≤4*movement k κ U s d*reference P J s:=by
  have h:=reference_shift data kp up J dn sm md
  have l:=(abs_le.mp (h (s-2*d) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]))).2
  have u:=(abs_le.mp (h (s+2*d) (by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]))).1
  unfold band
  have sub:{w|∀j,s+2*d≤fitFactor A w j}⊆{w|∀j,s-2*d≤fitFactor A w j}:=by
    intro w hw j
    exact le_trans (by linarith : s-2*d≤s+2*d) (hw j)
  have zm:Measurable (fitFactor A):=by unfold fitFactor;fun_prop
  rw [measureReal_diff sub (zm (orthant_measurable (flatCut (s+2*d)))),
    ←ref_eq data kp up J A fac,←ref_eq data kp up J A fac]
  linarith only [l,u]
end OrdinaryWildThreeHalves.EvenFit.Signed
