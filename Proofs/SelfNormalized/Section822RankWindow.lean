import SelfNormalized.Section822RankCost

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



def rankWidth (n:ℕ) (A:Matrix (Fin p) (Fin p) ℝ) (r κ U L:ℝ) (X:Table p):=
  √(logSize n p)*modulus n A r κ U L X

theorem rankWidth_nn [NeZero n] [NeZero p] (A:Matrix (Fin p) (Fin p) ℝ)
    (r:ℝ) (kp:0<κ) (U L:ℝ) (X:Table p):0≤rankWidth n A r κ U L X:=
  mul_nonneg (sqrt_nonneg _) (modulus_nn A r kp U L X)

theorem rankWidth_bound [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (X:Table p) (rn:0≤r) (rs:r≤s) (rt:r≤t)
    (hs:|s|≤L*√(logSize n p)) (ht:|t|≤L*√(logSize n p)):
    |gramResponse n P A t X - gramResponse n P A s X| ≤
      |t-s| * rankWidth n A r κ U L X:=by
  have dn:=zero_le_one.trans (logSize_ge_one n p)
  have ho:=one_le_sqrt.mpr (logSize_ge_one n p)
  have x:=mul_le_mul_of_nonneg_right (le_abs_self L) (sqrt_nonneg (logSize n p))
  have v:=mul_nonneg (abs_nonneg L) (sqrt_nonneg (logSize n p))
  let Y:=(|L|+2)*√(logSize n p)
  have b:2≤Y:=by unfold Y;linarith
  have a:|s|+2≤Y:=by unfold Y;linarith
  have c:|t|+2≤Y:=by unfold Y;linarith
  have f:1+|r|≤Y:=by rw [abs_of_nonneg rn];linarith [le_abs_self s]
  refine (mod_bound data kp up A fac X b f a c rn rs rt).trans_eq ?_
  unfold Y rankWidth modulus
  rw [mul_pow,show (√(logSize n p))^3=√(logSize n p)*logSize n p by
    rw [pow_succ,sq_sqrt dn,mul_comm]]
  ring

theorem rankWidth_charge [NeZero n] [NeZero p]
    (data:dataClass P M κ U) (wt:weightClass ν B) (up:0<U) (ep:0<η) (mn:0≤M)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A r∈Icc η (1-η)) (L:ℝ):
    Charge ((sample P n).prod (sample ν n))
      (fun u=>(rankWidth n A r κ U L (gramDiff P u.1+gramNoise id u.1 u.2))^2)
      (modPrice κ U L η*jointGramCost M B*(logSize n p^3/n)):=by
  have dn:=zero_le_one.trans (logSize_ge_one n p)
  have h:=(modulus_sq_charge (n:=n) data up ep A fac cent L ((sample P n).prod (sample ν n))
    (fun z=>gramDiff P z.1+gramNoise id z.1 z.2)
    (show 0≤jointGramCost M B by unfold jointGramCost;positivity)
    (by intros;simp only [gramDiff,Pi.add_apply,Pi.sub_apply,raw,gramNoise];fun_prop)
    (gram_sum_charge wt data)).mul dn
  simp only [rankWidth,mul_pow,sq_sqrt dn]
  exact ⟨h.meas,h.nn,h.int,h.est.trans_eq (by ring)⟩

def anchorGap (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t q:ℝ) (x:Rows n p) (w:Vec n):=
  populationBase n P A q-populationBase n P A t+gramResponse n P A t (gramNoise id x w)

theorem anchor_exact (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t q:ℝ) (x:Rows n p) (w:Vec n):
    (affineRank n P A q (gramDiff P x+gramNoise id x w) - affineRank n P A t (gramDiff P x))-
      anchorGap P A t q x w=
    gramResponse n P A q (gramDiff P x+gramNoise id x w) -
      gramResponse n P A t (gramDiff P x+gramNoise id x w):=by
  unfold anchorGap affineRank
  rw [map_add (gramResponse n P A t)]
  ring

end OrdinaryWildThreeHalves.EvenFit.One
