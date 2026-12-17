import SelfNormalized.Section818LargeSieve
import SelfNormalized.Section818LargePair
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)

/- Signed block expansion including the term for the empty intersection. -/
open scoped Classical in
def affineTerm (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (b:ℝ) (x:Rows n p) (t:ℝ) (J:Finset (Fin p)) : ℝ :=
  if J = ∅ then 1 else if J ⊆ keepColumns b x then
    let j:=coreIndex J
    avg (fun o:Orient p=>(2:ℝ)^J.card*
      signedRawOrthant (law o P) (fun i=>factor o A (j i)) j (rows o x) t (flatCut t))
  else 0

def tangentWeights (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) (t:ℝ) :=
  atoms (fitProb ν n) (maskPattern (keepColumns b x) (modulus (marked x t)) t)

theorem tangent_atoms (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) {t:ℝ} (tp:0<t)
    (J:Finset (Fin p)) :
    intersection (tangentWeights ν b x t) J=
      if J⊆keepColumns b x then rawLevel ν x t J else 0:=by
  unfold tangentWeights modulus
  rw [mask_atoms _ _ _ (fun j=>(marked_meas x t j).abs),maskMass]
  have r:=ratio_average ν x J tp
  unfold modulus at r
  rw [r]

theorem kept_iff (J:Finset (Fin p)) (x:Rows n p) (b:ℝ) :
    (∀l,x∉omittedColumn b (coreIndex J l)) ↔ J⊆keepColumns b x:=by
  rw [all_coreIndices J (fun j=>x∉omittedColumn b j)]
  exact forall_congr' fun j=>imp_congr_right fun _=>(mem_keep b x j).symm

theorem full_sum (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (b:ℝ) (x:Rows n p) {t:ℝ} (tp:0<t)
    (mp:1≤truncOrder (rate n p)):
    (∑i∈range (truncOrder (rate n p)+1),∑J∈(univ:Finset (Fin p)).powersetCard i,
      |intersection (tangentWeights ν b x t) J - affineTerm P A b x t J|)≤
      largeFull ν P A b t x:=by
  classical
  let m:=truncOrder (rate n p)
  let f:=fun J=>|intersection (tangentWeights ν b x t) J - affineTerm P A b x t J|
  have z:f ∅=0:=by
    unfold f tangentWeights modulus
    rw [mask_atoms _ _ _ (fun j=>(marked_meas x t j).abs)]
    simp [maskMass,exceed,affineTerm]
  have r:=filtered_sieve_levels mp f z
  rw [show truncOrder (rate n p)-1+2=truncOrder (rate n p)+1 by omega] at r
  refine r.le.trans ?_
  let g:=fun J:Finset (Fin p)=> avg (fun o:Orient p=>(2:ℝ)^J.card*largeFullBlock ν P A b t x J o)
  have gn (J):0≤g J:=by
    unfold g avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg;intro o _
    unfold largeFullBlock;dsimp only;split_ifs <;> positivity
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun J:Finset (Fin p)=>1≤J.card ∧ J.card≤m) Finset.univ) (fun i _ _=>gn i))
  apply sum_le_sum
  intro J j
  have card:= (mem_filter.mp j).2
  have ne:J≠∅:=Finset.card_pos.mp card.1 |>.ne_empty
  have hk:J.card∈Finset.Icc 1 m:=Finset.mem_Icc.mpr card
  unfold f affineTerm g
  rw [tangent_atoms ν b x tp,if_neg ne]
  by_cases keep:J⊆keepColumns b x
  · rw [if_pos keep,if_pos keep]
    apply (avg_sub ..).trans
    apply avg_le;intro o
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^J.card)]
    unfold largeFullBlock
    dsimp only
    rw [if_pos ⟨hk,(kept_iff J x b).mpr keep⟩]
  · rw [if_neg keep,if_neg keep,sub_zero,abs_zero]
    exact gn J

def affineCDF (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (b:ℝ) (x:Rows n p) (t:ℝ):=
  affinePartial (affineTerm P A b x t) (truncOrder (rate n p))

theorem tangent_error (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (b:ℝ) (x:Rows n p) {t:ℝ} (tp:0<t)
    (mp:1≤truncOrder (rate n p)):
    |tangentCDF ν b x t-affineCDF P A b x t| ≤ 2*largeFull ν P A b t x+
      level (tangentWeights ν b x t) (truncOrder (rate n p)):=by
  let T:=tangentWeights ν b x t
  let f:=affineTerm P A b x t
  let m:=truncOrder (rate n p)
  have raw:T ∅=tangentCDF ν b x t:=
    (mask_atom_empty _ _ _ _).trans (tangent_identity_cdf ν b x tp)
  have e:=affine_sieve T (fun j=>measureReal_nonneg) f mp
  rw [raw] at e
  have a:=full_sum ν P A b x tp mp
  have cost:|level T m - affineLayer f m|≤largeFull ν P A b t x:=by
    unfold level affineLayer
    rw [←sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((single_le_sum (f:=fun i=>∑J∈(univ:Finset (Fin p)).powersetCard i,|intersection T J-f J|)
      (fun i _=>sum_nonneg fun J _=>abs_nonneg (intersection T J-f J))
      (mem_range.mpr (Nat.lt_succ_self m))).trans a)
  have pos:0≤level T m:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg measureReal_nonneg (by split_ifs<;>norm_num)
  have lim:=abs_sub_abs_le_abs_sub (affineLayer f m) (level T m)
  rw [abs_of_nonneg pos,abs_sub_comm] at lim
  refine e.trans ((add_le_add_right a _).trans ?_)
  linarith only [cost,lim]

end OrdinaryWildThreeHalves.EvenFit
end
