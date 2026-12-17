import SelfNormalized.Section822RankFloor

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

def signedMark (t r:ℝ):=if r=t then r+1 else r
def signedMarked (x:Rows n p) (t:ℝ) (u:ℝ×Vec n):Vec p:=fun j=>signedMark t (ratio x u j)
theorem signed_mark_iff (t r:ℝ):t<signedMark t r ↔ t≤r:=by
  unfold signedMark;split_ifs <;> constructor <;> intro h <;> linarith +splitNe
theorem signed_meas (x:Rows n p) (t:ℝ) (j:Fin p):
    Measurable fun z=>signedMarked x t z j:=
  Measurable.ite (measurableSet_eq_fun (ratio_meas x j) measurable_const)
    ((ratio_meas x j).add_const _) (ratio_meas x j)

theorem ratio_signed (ν:ProbabilityMeasure ℝ) (x:Rows n p)
    (J:Finset (Fin p)) (t:ℝ):
    (fitProb ν n).real (exceed (signedMarked x t) J t)=rawLevel ν x t J:=by
  unfold rawLevel fitRawOrthant
  congr 1
  ext z
  change (∀j∈J,t<signedMarked x t z j) ↔ ∀i,t≤fitTrial (coreIndex J) x t z i
  rw [←all_coreIndices J (fun j=>t<signedMarked x t z j)]
  apply forall_congr'
  intro i
  let j:=coreIndex J i
  have gp:0<1+coordinateEmpiricalSquare j (resample x z.2):=by
    unfold coordinateEmpiricalSquare;positivity
  change t<signedMark t ((2*(z.1*(∑i,resample x z.2 i j)/√n))/
      (1+coordinateEmpiricalSquare j (resample x z.2))) ↔ _
  rw [signed_mark_iff,le_div_iff₀ gp]
  unfold fitTrial j
  constructor <;> intro h <;> linarith! only [h]

theorem signed_identity_cdf (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) (t:ℝ):
    maskCDF (fitProb ν n) (keepColumns b x) (signedMarked x t) t=tangentCDF ν b x t:=by
  let S:=keepColumns b x
  let E: Set (ℝ × Vec n):={z|∀j∈S,ratio x z j<t}
  have me:MeasurableSet E:=by
    unfold E;simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>
      measurableSet_lt (ratio_meas x j) measurable_const
  have eqe : maskCDF (fitProb ν n) S (signedMarked x t) t=(fitProb ν n).real E:=by
    unfold maskCDF
    congr 1
    ext z
    simp only [E,Set.mem_setOf_eq,signedMarked,←not_lt,signed_mark_iff]
    simp
  rw [eqe,fitProb,fitSignLaw,map_measureReal_apply (by fun_prop) me]
  unfold tangentCDF
  congr 1
  ext w
  change (∀j∈S,ratio x (1,w) j<t) ↔ _
  simp only [ratio,Set.mem_setOf_eq,one_mul,S]

def signedWeights (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) (t:ℝ) :=
  atoms (fitProb ν n) (maskPattern (keepColumns b x) (signedMarked x t) t)

theorem signed_atoms (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) (t:ℝ)
    (J:Finset (Fin p)) :
    intersection (signedWeights ν b x t) J=
      if J⊆keepColumns b x then rawLevel ν x t J else 0:=by
  unfold signedWeights
  rw [mask_atoms _ _ _ (signed_meas x t),maskMass]
  rw [ratio_signed ν x J t]

theorem signed_sum (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (b:ℝ) (x:Rows n p) (t:ℝ)
    (mp:1≤truncOrder (rate n p)):
    (∑i∈range (truncOrder (rate n p)+1),∑J∈(univ:Finset (Fin p)).powersetCard i,
      |intersection (signedWeights ν b x t) J - affineTerm P A b x t J|)≤
      largeFull ν P A b t x:=by
  classical
  let m:=truncOrder (rate n p)
  let f:=fun J=>|intersection (signedWeights ν b x t) J - affineTerm P A b x t J|
  have z:f ∅=0:=by
    unfold f signedWeights
    rw [mask_atoms _ _ _ (signed_meas x t)]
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
  rw [signed_atoms ν b x t,if_neg ne]
  by_cases keep:J⊆keepColumns b x
  · rw [if_pos keep,if_pos keep]
    unfold rawLevel largeFullBlock
    dsimp only
    rw [if_pos ⟨hk,(kept_iff J x b).mpr keep⟩]
  · rw [if_neg keep,if_neg keep,sub_zero,abs_zero]
    exact gn J


theorem finite_tangent (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (b:ℝ) (x:Rows n p) (t:ℝ)
    (mp:p<truncOrder (rate n p)):
    |tangentCDF ν b x t-affineCDF P A b x t| ≤ largeFull ν P A b t x:=by
  let T:=signedWeights ν b x t
  let f:=affineTerm P A b x t
  let m:=truncOrder (rate n p)
  have raw:T ∅=tangentCDF ν b x t:=
    (mask_atom_empty _ _ _ _).trans (signed_identity_cdf ν b x t)
  have m1:1≤m:=by exact Nat.succ_le_of_lt (Nat.zero_le p |>.trans_lt mp)
  have e:=affine_sieve T (fun j=>measureReal_nonneg) f m1
  have top:(univ:Finset (Fin p)).powersetCard m=∅:=by
    apply card_eq_zero.mp
    rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_eq_zero_of_lt mp]
  rw [raw,affineLayer,top,sum_empty,abs_zero,add_zero] at e
  exact e.trans (signed_sum ν P A b x t m1)

end OrdinaryWildThreeHalves.EvenFit.One
