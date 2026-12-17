import SelfNormalized.Section821OneUnmask
import SelfNormalized.Section820SpikeTilt

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η M₆:ℝ}

theorem amplified_price [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass6 P M κ U M₆) (an:0≤M₆) (up:0<U) (ep:0<η) (cp:0<c) (cu:c≤1/2)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) (ru:rate n p≤1) (T:ℝ):
    Charge (sample P n) (fun x=>maskBill A s (exp 7) c (amplify T x))
      (sumBudget U η (exp 7)*sixthConst (T^6*M₆) c*rate n p^2):=by
  let E(j:Fin p):Set (Rows n p):={x|amplify T x∈omittedColumn c j}
  have em(j):MeasurableSet (E j):=(omittedColumn_measurable c j).preimage
    (show Measurable (@amplify n p T) by unfold amplify;fun_prop)
  have cost(j): (sample P n).real (E j)≤sixthConst (T^6*M₆) c*rate n p^2:=by
    have a:0≤T^6*M₆:=by positivity
    have u:=sixth_price a cp ru (n:=n) (p:=p)
    have rp:0≤rate n p:=by have h:=logSize_ge_one n p;rw [rate_sqrt_form];positivity
    have r:rate n p^2≤1:=pow_le_one₀ rp ru
    exact (spike_mark P j an cp cu ru (data.2 j).1 (data.2 j).2 T).trans
      ((le_mul_of_one_le_right (by unfold price6;positivity)
        (one_le_pow₀ (logSize_ge_one n p))).trans (u.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (rate n p)]) (by unfold sixthConst;positivity))))
  rw [mul_assoc]
  have eq: (fun x:Rows n p=>maskBill A s (exp 7) c (amplify T x))=unionBill A s (exp 7) E:=by
    funext x
    rw [mask_as_union]
    apply sum_congr rfl;intro J _
    have e:x∈⋃j∈J,E j ↔ amplify T x∈⋃j∈J,omittedColumn c j:=by simp [E]
    by_cases h:x∈⋃j∈J,E j
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (e.mp h)]
    · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (mt e.mpr h)]
  rw [eq]
  exact union_charge data.1 fac up ep (exp_nonneg _) cent _ _ em (by unfold sixthConst;positivity) cost

theorem projected_unit [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ):
    |leftFit ν x t-fullFormula P A x t|≤1:=
  (clamp_distance (y:=fullCDF P A x t)
    (show leftFit ν x t∈Icc (0:ℝ) 1 from ⟨measureReal_nonneg,measureReal_le_one⟩)).trans (min_le_left ..)

/-- The same projected formula, with no fitted-data screen and no proxy,
approximates both strict CDFs at independently chosen radii. -/
theorem two_pass_full
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass6 P M κ U M₆ →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) V (C*(logSize n p^3/n)) ∧
    ∀x w,∀t q:ℝ,0<t → s≤t → |t|≤L*√(logSize n p) →
      0<q → s≤q → |q|≤L*√(logSize n p) →
      |leftFit ν x t-fullFormula P A x t|+
      |leftFit ν (resample x w) q-fullFormula P A (resample x w) q| ≤ V (x,w):=by
  obtain ⟨v,hv⟩:=wt.2.2.exists
  have bn:0≤B:=(abs_nonneg _).trans hv
  let a:ℝ:=(1/2)/4/(B+1)
  have ap:0<a:=by unfold a;positivity
  have au:a≤1/2:=by unfold a;rw [div_le_iff₀ (by positivity)];linarith
  have bp:(0:ℝ)<1/2:=by norm_num
  have sc:a*(B+1)≤(1/2)/4:=(div_mul_cancel₀ _ (show B+1≠0 by positivity)).le
  obtain ⟨H,hp,h⟩:=two_pass wt match3 kp up cp gap ep eu mn an bp le_rfl ap au sc L
  obtain ⟨R,rp,r⟩:=refit_envelope (κ:=κ) wt mn up ep (exp_nonneg 7) (exp_nonneg 7) (le_refl 0) 1
  let T:=Drop.stretch a B
  let F:=unmaskFactor κ U L
  let J:=sumBudget U η (exp 7)*sixthConst (T^6*M₆) a
  let D:=totalCost M U η (exp 7) 1
  have fn:0≤F:=unmask_nn kp U L
  have jn:0≤J:=by unfold J sumBudget sixthConst;positivity
  have dn:0≤D:=total_nn_cost mn _ _ _ _
  let K:=H+F*((J+D)+(J+R))
  have kn:0≤K:=by unfold K;positivity
  refine ⟨4*(1+K),by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  have unit(x:Rows n p)(w:Vec n)(t q:ℝ):|leftFit ν x t-fullFormula P A x t|+
      |leftFit ν (resample x w) q-fullFormula P A (resample x w) q| ≤2:=
    (add_le_add (projected_unit P A ν _ _) (projected_unit P A ν _ _)).trans (by norm_num)
  by_cases ru:rate n p≤1
  swap
  · refine ⟨fun _=>2,⟨measurable_const,fun _=>by norm_num,integrable_const _,?_⟩,
      fun x w t q _ _ _ _ _ _=>unit x w t q⟩
    rw [integral_const,measureReal_univ_eq_one,one_smul,←rate_squared]
    exact le_trans (by linarith : 2≤4*(1+K)) (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_of_not_ge ru)))
  obtain ⟨W,cw,e⟩:=h n p P A data fac s sn cent
  have raw:=(total_estimate (n:=n) (h:=n) (by omega) data.1 fac up ep eu (exp_nonneg 7) cent mn 1).1
  have del:=amplified_price data an up ep ap au A fac cent ru T
  have joint:=r n p P A data.1 fac s cent
  rw [←rate_squared] at cw joint
  have temp:=cw.add (((lift_charge (sample ν n) (del.add raw)).add
    ((lift_charge (sample ν n) del).add joint)).mul fn)
  rw [←add_mul,←add_mul,←add_mul,←mul_assoc F,←add_mul] at temp
  let μ:=(sample P n).prod (sample ν n)
  let E: Set (Rows n p×Vec n):={z|¬∀i,|z.2 i|≤B}
  have wb:∀ᵐ w ∂sample ν n,∀i,|w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  have zb:μ E=0:=ae_iff.mp (show ∀ᵐ z ∂μ,∀i,|z.2 i|≤B from Measure.quasiMeasurePreserving_snd.ae wb)
  have bad:μ.real E≤K*rate n p^2:=by rw [Measure.real,zb,ENNReal.toReal_zero];positivity
  obtain ⟨G,cg,dom,ex⟩:=charge_bad bad temp
  have cost:=cg.mul (by norm_num:(0:ℝ)≤2)
  refine ⟨_,⟨cost.meas,cost.nn,cost.int,cost.est.trans ?_⟩,?_⟩
  · rw [←rate_squared];linarith only [sq_nonneg (rate n p)]
  intro x w t q tp st tu qp sq qu
  change _ ≤ 2*G (x,w)
  by_cases bw:∀i,|w i|≤B
  swap
  · exact (unit x w t q).trans (le_mul_of_one_le_right (by norm_num) (ex (x,w) bw))
  have sub:=Drop.masks ap au (le_refl a) (le_refl (1/2)) au bn ru x w bw
  have sub₂:keepColumns a (amplify T x)⊆keepColumns (1/2) (bandProxy a (1/2) x w):=
    fun j hj=>(proxy_mem bp.le a x w j).mpr (Finset.mem_inter.mp (sub hj))
  have i:=no_screen data.1 kp up A fac (show agrees a x x from fun _ _ _=>rfl)
    (Finset.Subset.trans sub inter_subset_left) tu sn st
  have j:=no_screen data.1 kp up A fac (proxy_agrees bp.le a x w) sub₂ qu sn sq
  refine le_trans ?_ ((dom (x,w)).trans (by linarith only [cg.nn (x,w)] : G (x,w)≤2*G (x,w)))
  have nn:=mul_nonneg fn (joint.nn (x,w))
  dsimp only [envelopeCost,F,T] at nn ⊢
  have h₁:=abs_sub_le (leftFit ν x t) (clippedFormula P A a x t) (fullFormula P A x t)
  have h₂:=abs_sub_le (leftFit ν (resample x w) q) (clippedFormula P A (1/2)
    (bandProxy a (1/2) x w) q) (fullFormula P A (resample x w) q)
  dsimp only [T] at j
  linarith only [nn,h₁,h₂,i,j,e x w t q tp st tu qp sq qu]

#print axioms two_pass_full

end OrdinaryWildThreeHalves.EvenFit.One
