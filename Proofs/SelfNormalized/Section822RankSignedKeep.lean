import SelfNormalized.Section822RankSignedPath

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



open Drop Section811.Bridge
variable {a:ℝ}

theorem all_kept [NeZero n] [NeZero p] (wt:weightClass ν B)
    (data:dataClass P M κ U) (mn:0≤M) (ap:0<a) (ab:a≤b) (bu:b≤1/2)
    (ru:rate n p≤1):
    ((sample P n).prod (sample ν n)).real
      {z | ¬(keepColumns a z.1=Finset.univ ∧ keepColumns b (resample z.1 z.2)=Finset.univ)} ≤
      p*deletionConstant ((Drop.stretch a B)^4*M) a*(rate n p)^2:=by
  obtain ⟨v,hv⟩:=wt.2.2.exists
  have bn:0≤B:=(abs_nonneg v).trans hv
  let μ:=(sample P n).prod (sample ν n)
  let E:Fin p→Set (Rows n p):=fun j=>{x|amplify (Drop.stretch a B) x∈omittedColumn a j}
  let F:=⋃j,E j
  have cost(j:Fin p):(sample P n).real (E j)≤deletionConstant ((Drop.stretch a B)^4*M) a*(rate n p)^2:=
    basic_mark4 P j mn ap (ab.trans bu) ru (data.1 j).2.2.1 (data.1 j).2.2.2 _
  have wb:∀ᵐ w ∂sample ν n,∀i,|w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  have bw:∀ᵐ z ∂μ,∀i,|z.2 i|≤B:=Measure.quasiMeasurePreserving_snd.ae wb
  refine le_trans (b:=μ.real (F ×ˢ (Set.univ:Set (Vec n)))) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [bw] with z hz
    intro bad
    refine ⟨?_,Set.mem_univ _⟩
    by_contra h
    have k(j:Fin p):j∈keepColumns a (amplify (Drop.stretch a B) z.1):=
      (mem_keep ..).mpr (fun e=>h (Set.mem_iUnion.mpr ⟨j,e⟩))
    have d(j:Fin p):=Finset.mem_inter.mp
      (masks ap ab le_rfl bu (ab.trans bu) bn ru z.1 z.2 hz (k j))
    exact bad ⟨Finset.eq_univ_of_forall (fun j=>(d j).1),Finset.eq_univ_of_forall (fun j=>(d j).2)⟩
  · unfold μ
    rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    refine (measureReal_iUnion_fintype_le (μ:=sample P n) E).trans
      ((sum_le_sum (s:=Finset.univ) fun j _=>cost j).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem finite_order [NeZero n] [NeZero p] {N:ℕ} (dim:p≤N)
    (small:rate n p≤exp (-(N:ℝ))):p<truncOrder (rate n p):=by
  have h:4*log (exp 1/rate n p)≤(truncOrder (rate n p):ℝ):=Nat.le_ceil _
  rw [Real.log_div (exp_pos _).ne' (positive_rate n p).ne',Real.log_exp] at h
  have a:=Real.log_le_log (positive_rate n p) small
  rw [Real.log_exp] at a
  apply lt_of_le_of_lt dim
  exact_mod_cast (show (N:ℝ)<(truncOrder (rate n p):ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) N])

end OrdinaryWildThreeHalves.EvenFit.One
