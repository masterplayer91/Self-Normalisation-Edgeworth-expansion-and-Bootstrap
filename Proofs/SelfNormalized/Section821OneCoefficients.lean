import SelfNormalized.Section821OneTensor
import SelfNormalized.Section821OnePopulation

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)

namespace Trilinear
def price (κ U L:ℝ):=27*skewConst (1/κ) (maskConst κ U) L
theorem price_nn (kp:0<κ) (U L:ℝ):0≤price κ U L:=by
  unfold price skewConst hermCost maskConst;positivity

theorem small_size (u:Vec k) (hu:∀i,|u i|≤3):
    size u≤3*(1+(k:ℝ)):=by
  have h(i):u i^2≤(3:ℝ)^2:=sq_le_sq.mpr ((hu i).trans (le_abs_self _))
  have e:=sum_le_sum (s:=univ) fun i _=>h i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact sqrt_le_iff.mpr ⟨by positivity,e.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])⟩

theorem tensor_mass {r:ℝ} (V:Fin k→Vec p) (kp:0<κ) (en:∀j,energy (V j)≤1/κ)
    (t:ℝ) (r1:1≤r) (tu:|t|≤L*r) (E:Set (Vec p)) (hp:0<(fitStd p).real E)
    (he:(1+|t|)^2*(1/κ)/2-(1+|t|)*((1+|t|)*(1+k)*maskConst κ U)≤log ((fitStd p).real E))
    (i j l:Fin k):
    |tensor V t E i j l| ≤ price κ U L*r^3*
      (exp 7^k*(fitStd p).real E*(1+k)^3):=by
  let m:=1+(k:ℝ)
  let q:=1+|t|
  let b:=q*m*maskConst κ U
  have hn:0≤maskConst κ U:=by unfold maskConst;positivity
  have bn:0≤b:=by unfold b q m; positivity
  have mp:0≤m:=by unfold m;positivity
  have q1:1≤q:=le_add_of_nonneg_right (abs_nonneg _)
  have hc:0≤hermCost q b (1/κ):=by unfold hermCost q;positivity
  have z:=herm_scale hn (one_div_nonneg.mpr kp.le) k r1 tu
  have z':hermCost q b (1/κ)*m^3 ≤ exp 7^k*skewConst (1/κ) (maskConst κ U) L*r^3:=
    (le_mul_of_one_le_right (by positivity) (by unfold m;linarith [Nat.cast_nonneg (α:=ℝ) k] :
      1≤2*m)).trans z
  apply coeff_bound; intro u hu
  have e:=row_bound V kp en u t q1 (le_add_of_nonneg_left zero_le_one) bn E hp he
  have h:=mul_le_mul_of_nonneg_left (small_size u hu) mp
  have sn:0≤size u:=sqrt_nonneg _
  have f:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg mp sn) h 3)
    (mul_nonneg hc hp.le)
  have g:=mul_le_mul_of_nonneg_right z' (mul_nonneg hp.le (show 0≤(3*m)^3 by positivity))
  refine (e.trans f).trans (le_trans ?_ (g.trans_eq ?_))
  · unfold m;exact le_of_eq (by ring)
  · unfold price m;ring

theorem tensor_weight [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t)
    (J:Finset (Fin p)) (i j l:Fin J.card):
    let V:=fun i=>A (coreIndex J i)
    |tensor (fitDual P (coreIndex J) V) t (fitFactor V ⁻¹' orthant (flatCut t)) i j l| ≤
      price κ U L*√(logSize n p)^3*(weight A s (exp 7) J*(1+J.card)^3):=by
  let h:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation P h)⁻¹
  let R:=fun i=>A (h i)
  let E:=fitFactor R ⁻¹' orthant (flatCut t)
  have sp:=population_block_inverse_spectrum P data kp up h
  have c:(fitStd p).real E=upperIntersection A J t:=ordinary_Gaussian data A fac J t
  have e:(fitStd p).real E=gaussianOrthantMass H (flatCut t):=by
    rw [population_intersection_precision P data kp up A fac J t] at c;exact c
  have hp:0<(fitStd p).real E:=e.symm ▸
    (gaussianMass_pos_one H (one_div_pos.mpr up) (fun z=>(sp.2.2.2 z).1) (flatCut t)).1
  have g:=mask_log H kp up (fun z=>(sp.2.2.2 z).1) (fun z=>(sp.2.2.2 z).2) t
  rw [←e] at g
  have en:=fit_dual_energy data kp up R h (fun i l=>fac (h i) (h l))
  have u:=tensor_mass _ kp en t (one_le_sqrt.mpr (logSize_ge_one n p)) tu E hp g i j l
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have gm : upperIntersection A J t ≤ upperIntersection A J s :=
    measureReal_mono (fun _ hx i hi => st.trans_lt (hx i hi)) (measure_ne_top _ _)
  rw [c] at u
  have b:=(mul_le_mul_of_nonneg_left gm (show 0≤exp 7^J.card by positivity)).trans
    (weight_upper (exp_nonneg _) sn A J)
  exact u.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (by positivity))
    (mul_nonneg (price_nn kp _ _) (by positivity)))

end Trilinear

end OrdinaryWildThreeHalves.EvenFit.One
