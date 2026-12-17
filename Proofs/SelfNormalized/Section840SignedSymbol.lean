import SelfNormalized.Section840SignedTaylor
import SelfNormalized.Section840SignedHermite
import SelfNormalized.Section840CoreStrip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open One.Refit (contour)
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


theorem one_row [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (st:Strip n J h θ s H T B c) (t:Vec k)
    (w:Scale (contour θ t) s (logSize n p) V) :
    let a:=contour θ t
    let j:=symbol n P a J s h
    let R:=Motion.price k L M
    Integrable (signedJet n a J s h) (P:Measure (Vec p)) ∧
    ‖j‖≤rawFee n V B c R 3 ∧
    ‖valAt P n θ t J s h H T 1-(1+base P n a J+j)‖ ≤ 2*rawFee n V B c R 4 := by
  intro a j R
  let z:=Z n a J
  let d:=shift n a s (logSize n p) J h
  let E:=guard J h H T
  let f:=fw E z d
  have em:=guard_meas J sc.meas H T
  have zm:Measurable z:=by unfold z Z linearWave rawBlockRow;fun_prop
  have dm:Measurable d:=by
    have hm:=sc.meas
    unfold d shift common Dq quadraticWave rawBlockRow;fun_prop
  have plus:signedZ n 1 a J=z:=by funext x;simp [signedZ,z]
  have hc:cap E z d c:=by
    rw [←plus]
    intro x good
    rw [show (signedZ n 1 a J x-d x).re = _ from phase_real n 1 J s _ h θ t x]
    exact st.upper 1 (by norm_num) x good
  have fi:Integrable f (P:Measure (Vec p)):=fw_int hc em zm dm
  have cr:=wallet_charge sc data J
  have vn:=w.nonneg
  have vn':0≤2*V/√n:=by positivity
  have pt(x:Vec p)(i:ℕ)(q:mass J h x^i≤64*wallet J h x) :
      radius (z x) (d x)^i≤64*(2*V/√n)^i*wallet J h x := by
    refine (pow_le_pow_left₀ (rnon _ _) (scaled_radius w n J h x) i).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left q (pow_nonneg vn' i)).trans_eq (by ring)
  have bn:=st.bn
  have bound(x):‖signedJet n a J s h x‖≤fee c (2*V/√n) B 3 * wallet J h x:=by
    refine (One.skew_le (z x) (d x)).trans ?_
    unfold fee
    rw [mul_assoc,add_mul]
    exact mul_le_mul (by linarith only [(cost_big c).1])
      ((pt x 3 (mass_bound3 J h x)).trans (le_add_of_nonneg_right (mul_nonneg bn (cr.nn _))))
      (pow_nonneg (rnon ..) 3) (cost_nn _)
  have ji:Integrable (signedJet n a J s h) (P:Measure (Vec p)):=by
    have eq:signedJet n a J s h=fun x=>One.skew (z x) (d x):=rfl
    have jm:Measurable (signedJet n a J s h):=by rw [eq];unfold One.skew;fun_prop
    exact (cr.int.const_mul _).mono' jm.aestronglyMeasurable (ae_of_all _ bound)
  refine ⟨ji,norm_price cr _ (fee_nn c vn' bn 3) bound,?_⟩
  let g:=fun x=>1+core (z x) (d x)+z x+signedJet n a J s h x
  have val(x):‖f x-g x‖≤2*fee c (2*V/√n) B 4 * wallet J h x:=by
    have alt:f x=Complex.exp (z x-d x) ∨ f x=0:=by
      by_cases u:x∈E
      · exact Or.inl (Set.indicator_of_mem u _)
      · exact Or.inr (Set.indicator_of_not_mem u _)
    have ez:(if f x=0 then (1:ℝ) else 0)≤B*wallet J h x:=by
      split
      · rename_i hx
        apply guard_price J st.hn st.tn bn st.bh st.bt
        intro u
        unfold f fw at hx
        rw [Set.indicator_of_mem (show x∈E from u)] at hx
        exact Complex.exp_ne_zero _ hx
      · exact mul_nonneg bn (cr.nn _)
    have eg:g x=1+z x+core (z x) (d x)+One.skew (z x) (d x):=by
      change 1+core (z x) (d x)+z x+One.skew (z x) (d x)=_
      ring
    rw [eg]
    refine (taylor_cap (z x) (d x) (f x) (fw_le hc x) alt).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add (pt x 4 (mass_bound J h x)) ez)
      (mul_nonneg (by norm_num) (cost_nn c))).trans_eq (by unfold fee;ring)
  obtain ⟨zi,ze⟩:=Z_mean data n a J
  obtain ⟨qi,qe⟩:=center (n:=n) data sc a s (logSize n p) J
  have h₁:=norm_price cr (fun x=>f x-g x) (mul_nonneg (by norm_num: (0:ℝ)≤2)
    (fee_nn c vn' bn 4)) val
  unfold g at h₁
  erw [integral_sub fi ((qi.add zi).add ji),integral_add (qi.add zi) ji,integral_add qi zi,
    ze,add_zero,qe] at h₁
  dsimp only [valAt]
  rw [show signedZ n 1 (contour θ t) J=z from plus]
  exact h₁.trans_eq (by unfold rawFee R;ring)
#print axioms one_row
end OrdinaryWildThreeHalves.EvenFit.Signed
