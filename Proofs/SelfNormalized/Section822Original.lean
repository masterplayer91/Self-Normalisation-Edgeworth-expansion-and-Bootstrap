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

def original (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p)
    (h:Vec p→ℝ) (H T s:ℝ) :=
  (draw P n).real (retainedSet n J h H T ∩ {z|∀j,s<trial J s (motion h) z j})

theorem original_bracket (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p)
    (hm:Measurable h) (H T s:ℝ) {v:ℝ≥0} (vp:v≠0) {d:ℝ} (dn:0≤d) :
    retainedOrthant n P J h H T s v (flatCut (s+d)) - noiseCost k v d ≤
      original n P J h H T s ∧
    original n P J h H T s ≤ retainedOrthant n P J h H T s v (flatCut (s-d)) + noiseCost k v d := by
  have b:=blur_sandwich (draw P n) (retainedSet n J h H T) (trial J s (motion h)) vp dn s
  rw [retained_eq P n J hm _ _ _ vp,retained_eq P n J hm _ _ _ vp]
  refine ⟨b.1,le_trans ?_ b.2⟩
  exact measureReal_mono (fun _ hx=>⟨hx.1,fun j=>(hx.2 j).le⟩)

theorem compare {f g r:ℝ→ℝ} {s d e z R A u:ℝ}
    (fd:f (s+d)-e≤u ∧ u≤f (s-d)+e)
    (gd:r (s+2*d)≤g (s+d)+e ∧ g (s-d)-e≤r (s-2*d))
    (sm:∀t:ℝ,|t-s|≤d→|f t-g t|≤z*r t)
    (maj:∀t:ℝ,|t-s|≤d → r t≤A*r s)
    (sh:∀t:ℝ,|t-s|≤2*d→|r t-r s|≤R*r s)
    (dn:0≤d) (zn:0≤z) : |u-r s|≤ (z*A+R)*r s+2*e := by
  have a:|s+d-s|≤d:=by rw [add_sub_cancel_left,abs_of_nonneg dn]
  have b:|s-d-s|≤d:=by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg dn]
  have q:=abs_le.mp ((sm _ a).trans (mul_le_mul_of_nonneg_left (maj _ a) zn))
  have h:=abs_le.mp ((sm _ b).trans (mul_le_mul_of_nonneg_left (maj _ b) zn))
  have x:=abs_le.mp (sh (s+2*d) (by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]))
  have y:=abs_le.mp (sh (s-2*d) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (by positivity)]))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
