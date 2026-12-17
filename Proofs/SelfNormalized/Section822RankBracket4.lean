import SelfNormalized.Section822RankFreeze4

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



open Section811.Bridge
variable {δ:ℝ}

def belowGap4 [NeZero p] (r L:ℝ) (x:Rows n p) (Z:Vec n→ℝ) (W:Rows n p×Vec n→ℝ):=
  {w|W (x,w)<1 ∧ r≤OrdinaryWildThreeHalves.score x ∧
   OrdinaryWildThreeHalves.score (resample x w)≤topRadius n p L ∧ Z w< -W (x,w)}

def aboveGap4 [NeZero p] (r L:ℝ) (x:Rows n p) (Z:Vec n→ℝ) (W:Rows n p×Vec n→ℝ):=
  {w|W (x,w)<1 → r≤OrdinaryWildThreeHalves.score (resample x w) →
   OrdinaryWildThreeHalves.score x≤topRadius n p L → Z w≤W (x,w)}

/-- The multiplier correction in this bracket uses only the original
score in its coefficient. The second score still enters the weighted
empirical cubic. No independence of that score from the multipliers is used. -/
theorem frozen_ranks4
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (L:ℝ)
    (dp:0<δ) (du:δ<1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    rate n p≤1 → ∀r:ℝ, 0<r → r≤topRadius n p L → curve A r∈Icc η (1-η) →
    ∃(V:Rows n p→ℝ) (T:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) T (C*(logSize n p^3/n)) ∧
      ∀x, early4 P A r L x-V x ≤ outerRank ν x ∧ outerRank ν x ≤ late4 P A r L x+V x ∧
        (rankCenter A r L x∈Icc δ (1-δ) →
        (sample ν n).real (belowGap4 r L x (frozenGap4 P A r L x) T) ≤ strictSecondRank ν x ∧
        weakSecondRank ν x ≤ (sample ν n).real (aboveGap4 r L x (frozenGap4 P A r L x) T)):=by
  obtain ⟨C,cc,h⟩:=adaptive_ranks_centered wt match3 kp up cp gap ep eu mn L
  obtain ⟨D,dpos,entry⟩:=cube_refit_charge (κ:=κ) (U:=U) wt mn
  obtain ⟨K,kp',inv⟩:=inverse_pair up dp du
  have gn:=guard_pos K dp
  have rn:=rank_price_nn4 kp U L η M B D mn dpos.le
  let Q:=guardPrice K δ*(C+rankPrice4 κ U L η M B D)
  have qn:0≤Q:=by unfold Q;positivity
  refine ⟨C+Q,by positivity,?_⟩
  intro n p _ _ P A data fac ru r rp rb cent
  obtain ⟨V,W,vc,wc,g⟩:=h n p P A data fac r rp rb cent
  have ec:=rank_energy_charge4 (n:=n) data wt kp up ep mn A fac cent dpos.le (entry n p P data) L
  have tc:=(wc.add ec).mul gn.le
  have bn:0≤logSize n p^3/n:=by have :=logSize_ge_one n p;positivity
  refine ⟨V,_,⟨vc.meas,vc.nn,vc.int,vc.est.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right qn) bn)⟩,
    ⟨tc.meas,tc.nn,tc.int,tc.est.trans ?_⟩,?_⟩
  · rw [←add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left cc.le) bn
  intro x
  obtain ⟨a,b,c,d⟩:=g x
  refine ⟨a,b,?_⟩
  intro mid
  let Z:=frozenGap4 P A r L x
  let T:=fun z:Rows n p×Vec n=>guardPrice K δ*(W z+rankEnergy4 P A r κ U L η z.1 z.2)
  have small(w:Vec n) (s:T (x,w)<1):rankEnergy4 P A r κ U L η x w≤1:=by
    have gp:1≤guardPrice K δ:=by
      have := sign_cost_nonneg K dp
      unfold guardPrice
      linarith only [this,show 0≤16/δ^2 by positivity]
    exact le_trans (le_add_of_nonneg_left (wc.nn (x,w)))
      ((le_mul_of_one_le_left (add_nonneg (wc.nn (x,w)) (ec.nn (x,w))) gp).trans s.le)
  have e(w:Vec n) (s:T (x,w)<1) (large:T (x,w)< |Z w|):=
    signed_guard dp du (ec.nn (x,w)) (wc.nn (x,w)) mid
      (frozen_estimates4 data kp up ep A fac cent rp rb ru x w (small w s)).1
      (frozen_estimates4 data kp up ep A fac cent rp rb ru x w (small w s)).2
      (freeze_gap4 data kp up ep dp du A fac cent rp rb ru kp'.le
        (fun {_ _}=>inv p P A data fac) x w mid (small w s)) large
  constructor
  · refine le_trans (measureReal_mono ?_) c
    rintro w ⟨s,i,j,neg⟩
    change Z w< -T (x,w) at neg
    have z:Z w<0:=neg.trans_le (neg_nonpos.mpr (tc.nn (x,w)))
    obtain ⟨a,b,c,d,_⟩:=e w s (by rw [abs_of_neg z];linarith only [neg])
    have l:=d z
    apply (certain_iff_centered P A r L x w W (wc.nn _)).mpr
    refine ⟨i,j,a,c,by linarith only [b,l,wc.nn (x,w)],?_⟩
    unfold adaptiveGap_centered;linarith only [l]
  · refine d.trans (measureReal_mono ?_)
    intro w hw s i j
    change Z w≤T (x,w)
    apply le_of_not_gt; intro pos
    have z:0<Z w:=(tc.nn (x,w)).trans_lt pos
    obtain ⟨a,b,c,_,d⟩:=e w s (by rw [abs_of_pos z];exact pos)
    have l:=d z
    apply ((excluded_iff_centered P A r L x w W (wc.nn _)).mpr ?_) hw
    refine ⟨i,j,by linarith only [a,l,wc.nn (x,w)],c,b,?_⟩
    unfold adaptiveGap_centered;linarith only [l]

end OrdinaryWildThreeHalves.EvenFit.One
