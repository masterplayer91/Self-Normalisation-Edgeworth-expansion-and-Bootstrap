import SelfNormalized.Section822RankLayer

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



def gramMod (A:Matrix (Fin p) (Fin p) ℝ) (r κ U:ℝ) (X:Table p):=
  ∑J:Finset (Fin p), motionWeight A r κ U J * total (extract (coreIndex J) X)

def gramModRoot (A:Matrix (Fin p) (Fin p) ℝ) (r κ U:ℝ) (X:Table p):=
  ∑J:Finset (Fin p), motionWeight A r κ U J * √(total (extract (coreIndex J) X))

theorem mod_root_nn (A:Matrix (Fin p) (Fin p) ℝ) (r κ U:ℝ) (X:Table p):
    0≤gramModRoot A r κ U X:=
  sum_nonneg (fun _ _=>mul_nonneg (motion_weight_nn ..) (sqrt_nonneg _))

theorem mod_bound [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (X:Table p) (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B)
    (ht:|t|+2≤B) (rn:0≤r) (rs:r≤s) (rt:r≤t):
    |gramResponse n P A t X - gramResponse n P A s X| ≤
      (lipFactor κ U * B^3 * |t-s|) * gramModRoot A r κ U X:=by
  have h:=partial_bound (fun J=>gramLayer P A t J X) (fun J=>gramLayer P A s J X)
    (truncOrder (rate n p))
  simp only [gramResponse,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  unfold gramModRoot
  rw [mul_sum]
  apply h.trans;apply sum_le_sum
  intro J _
  rcases le_total s t with st|ts
  · rw [abs_of_nonneg (sub_nonneg.mpr st)]
    exact layer_motion data kp up A fac X hb hr hs (by linarith) rn rs st J
  · rw [abs_sub_comm,abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr ts)]
    exact layer_motion data kp up A fac X hb hr ht (by linarith) rn rt ts J

def modConst (κ U η:ℝ):=sumBudget U η (exp (fitShift κ U))

theorem mod_square [NeZero p]
    (data:dataClass P M κ U) (up:0<U) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (X:Table p):
    (gramModRoot A r κ U X)^2≤modConst κ U η*gramMod A r κ U X:=by
  let w:=motionWeight A r κ U
  let y:=fun J:Finset (Fin p)=>total (extract (coreIndex J) X)
  have wn(J):0≤w J:=motion_weight_nn ..
  have yn(J):0≤y J:=total_nn ..
  have b:∑J,w J ≤modConst κ U η:=by
    apply le_trans _ (weight_bound data fac up ep (exp_nonneg (fitShift κ U)) cent)
    refine sum_le_sum fun J _=>mul_le_mul_of_nonneg_left ?_ (weight_nn (exp_nonneg _) ..)
    refine (mul_le_mul_of_nonneg_left
      (show (J.card:ℝ)≤1+J.card from le_add_of_nonneg_left zero_le_one) (sq_nonneg _)).trans ?_
    rw [←pow_succ]
    exact pow_le_pow_right₀ (by simp) (by decide)
  exact (sum_weight_square w y wn yn).trans
    (mul_le_mul_of_nonneg_right b (sum_nonneg fun j _=>mul_nonneg (wn j) (yn j)))

end OrdinaryWildThreeHalves.EvenFit.One
