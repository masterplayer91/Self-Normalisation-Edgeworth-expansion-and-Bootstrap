import SelfNormalized.Section828JointBounds
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
variable {g h:RankPlane p→ℂ}

open scoped ComplexConjugate

def reflectedWeight (h:RankPlane p→ℂ) (z:RankPlane p):ℂ:=conj (h (-z))

theorem rank_neg_volume (p:ℕ):
    MeasurePreserving (fun z:RankPlane p=>-z) volume volume:=
  (Measure.measurePreserving_neg (volume:Measure (NumSpace p))).prod
    (Measure.measurePreserving_neg (volume:Measure (ScatterSpace p)))

theorem rank_neg_int (p:ℕ) {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f:RankPlane p→F):
    (∫z,f (-z))=∫z,f z:=
  (rank_neg_volume p).integral_comp (Homeomorph.neg _).measurableEmbedding f

theorem spectral_reflected (wh:spectralWeight volume c k n V h):
    spectralWeight volume c k n V (reflectedWeight h):=by
  have e: (fun z=>‖reflectedWeight h z‖*freqAmp z^12)=
      fun z=>‖h (-z)‖*freqAmp (-z)^12:=by
    funext z;simp [reflectedWeight,freqAmp]
  refine ⟨?_,?_,?_,?_⟩
  · unfold reflectedWeight
    exact Complex.continuous_conj.measurable.comp (wh.1.comp measurable_neg)
  · rw [e]
    exact ((rank_neg_volume p).integrable_comp_emb (Homeomorph.neg _).measurableEmbedding).mpr wh.2.1
  · change (∫z,(fun z=>‖reflectedWeight h z‖*freqAmp z^12) z)≤_
    rw [e]
    exact (rank_neg_int p (fun z=>‖h z‖*freqAmp z^12)).trans_le wh.2.2.1
  refine le_trans ?_ wh.2.2.2
  apply le_of_eq
  refine Eq.trans ?_ (rank_neg_int p
    (fun z=>‖h z‖*freqAmp z^12*exp (-c*firstEnergy z)))
  apply integral_congr_ae
  filter_upwards with z
  simp [reflectedWeight,freqAmp,firstEnergy]

theorem rawOsc_neg (x:Rows n p) (u:RankPlane p):
    rawOsc (-u) x=conj (rawOsc u x):=by
  have e:planePair (-u) (point x)= -planePair u (point x):=by
    simp only [planePair,Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    ring
  rw [rawOsc,rawOsc,e,←Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul]

theorem gaussOsc_neg (x:Rows n p) (u:RankPlane p):
    gaussOsc (-u) x=conj (gaussOsc u x):=by
  rw [gaussOsc,gaussOsc,scatterPhase_sum,scatterPhase_sum]
  rw [map_mul,←Complex.exp_conj]
  have e:gaussCF x (-u)=conj (gaussCF x u):=by
    simp only [gaussCF,gaussArm,rowNormal,phaseS,Prod.fst_neg,Pi.neg_apply,neg_mul,
      Finset.sum_neg_distrib,neg_div,neg_sq,map_prod,Complex.conj_ofReal]
  rw [e]
  simp only [Prod.snd_neg,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg]

theorem evenDiff_neg (x:Rows n p) (u:RankPlane p):
    evenDiff (-u) x=conj (evenDiff u x):=by
  rw [evenDiff,evenDiff,show flipNum (-u)= -flipNum u from rfl,
    rawOsc_neg,rawOsc_neg,gaussOsc_neg]
  simp [map_ofNat]

theorem reflected_response (h:RankPlane p→ℂ) (x:Rows n p):
    (∫u,reflectedWeight h u*evenDiff u x)=conj (∫u,h u*evenDiff u x):=by
  rw [←integral_conj]
  refine Eq.trans ?_ (rank_neg_int p (fun u=>conj (h u*evenDiff u x)))
  apply integral_congr_ae
  filter_upwards with u
  rw [reflectedWeight,map_mul,evenDiff_neg,starRingEnd_self_apply]

#print axioms spectral_reflected
#print axioms reflected_response
end SelfNormalized.TwoRunBounds.Pop
end
