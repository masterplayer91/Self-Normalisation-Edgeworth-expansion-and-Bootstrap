import SelfNormalized.Section819OneScatter
import SelfNormalized.Section818LargeLevel
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)
open Section811.Bridge

def rawLevel (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ) (J:Finset (Fin p)) :=
   fitRawOrthant ν (coreIndex J) x t (flatCut t)

theorem mark_iff {t:ℝ} (tp:0<t) (r:ℝ): t<strictMark t r ↔ t≤r:=by
  unfold strictMark; split_ifs <;> constructor <;> intro h <;> linarith +splitNe

theorem ratio_orthant (ν:ProbabilityMeasure ℝ) (x:Rows n p)
    (J:Finset (Fin p)) {t:ℝ} (tp:0<t):
    (fitProb ν n).real (exceed (marked x t) J t)=rawLevel ν x t J:=by
  unfold rawLevel fitRawOrthant
  congr 1
  ext z
  change (∀j∈J,t<marked x t z j) ↔ ∀i,t≤fitTrial (coreIndex J) x t z i
  rw [←all_coreIndices J (fun j=>t<marked x t z j)]
  apply forall_congr'
  intro i
  let j:=coreIndex J i
  have gp:0<1+coordinateEmpiricalSquare j (resample x z.2):=by
    unfold coordinateEmpiricalSquare;positivity
  change t<strictMark t ((2*(z.1*(∑i,resample x z.2 i j)/√n))/
      (1+coordinateEmpiricalSquare j (resample x z.2))) ↔ _
  rw [mark_iff tp,le_div_iff₀ gp]
  unfold fitTrial j
  constructor <;> intro h <;> linarith! only [h]

theorem tangent_identity_cdf (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) {t:ℝ} (tp:0<t):
    maskCDF (fitProb ν n) (keepColumns b x) (marked x t) t=tangentCDF ν b x t:=by
  let S:=keepColumns b x
  let E: Set (ℝ × Vec n):={z|∀j∈S,ratio x z j<t}
  have me:MeasurableSet E:=by
    unfold E;simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>
      measurableSet_lt (ratio_meas x j) measurable_const
  have eqe : maskCDF (fitProb ν n) S (marked x t) t=(fitProb ν n).real E:=by
    unfold maskCDF
    congr 1
    ext z
    simp only [E,Set.mem_setOf_eq,marked,←not_lt,mark_iff tp]
    simp
  rw [eqe,fitProb,fitSignLaw,map_measureReal_apply (by fun_prop) me]
  unfold tangentCDF
  congr 1
  ext w
  change (∀j∈S,ratio x (1,w) j<t) ↔ _
  simp only [ratio,Set.mem_setOf_eq,one_mul,S]

open scoped Classical in
def largeFullBlock (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (b t : ℝ)
    (x : Rows n p) (J : Finset (Fin p)) : ℝ :=
  let j := coreIndex J
  if J.card ∈ Finset.Icc 1 (truncOrder (rate n p)) ∧ (∀ l, x ∉ omittedColumn b (j l)) then
      |fitRawOrthant ν j x t (flatCut t) - signedRawOrthant P (fun i=>A (j i)) j x t (flatCut t)|
  else 0

def largeFull (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (b t : ℝ) (x : Rows n p) :=
  ∑ J : Finset (Fin p), largeFullBlock ν P A b t x J
open scoped Classical in
def affineTerm (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (b:ℝ) (x:Rows n p) (t:ℝ) (J:Finset (Fin p)) : ℝ :=
  if J = ∅ then 1 else if J ⊆ keepColumns b x then
    let j:=coreIndex J
    signedRawOrthant P (fun i=>A (j i)) j x t (flatCut t)
  else 0

def tangentWeights (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) (t:ℝ) :=
  atoms (fitProb ν n) (maskPattern (keepColumns b x) (marked x t) t)

theorem tangent_atoms (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) {t:ℝ} (tp:0<t)
    (J:Finset (Fin p)) :
    intersection (tangentWeights ν b x t) J=
      if J⊆keepColumns b x then rawLevel ν x t J else 0:=by
  unfold tangentWeights
  rw [mask_atoms _ _ _ (marked_meas x t),maskMass]
  rw [ratio_orthant ν x J tp]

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
    unfold f tangentWeights
    rw [mask_atoms _ _ _ (marked_meas x t)]
    simp [maskMass,exceed,affineTerm]
  have r:=filtered_sieve_levels mp f z
  rw [show truncOrder (rate n p)-1+2=truncOrder (rate n p)+1 by omega] at r
  refine r.le.trans ?_
  let g:=fun J:Finset (Fin p)=>largeFullBlock ν P A b t x J
  have gn (J):0≤g J:=by
    unfold g largeFullBlock;dsimp only;split_ifs <;> positivity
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
    unfold rawLevel largeFullBlock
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


end OrdinaryWildThreeHalves.EvenFit.One
