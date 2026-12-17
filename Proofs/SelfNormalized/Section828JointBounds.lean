import SelfNormalized.Section828Symbols
import SelfNormalized.Section827MixFubini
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


theorem gaussOsc_cont (n p:ℕ):
    Continuous (fun v:Rows n p × RankPlane p=>gaussOsc v.2 v.1):=by
  unfold gaussOsc scatterPhase gaussCF gaussArm rowNormal phaseS quad rawFeature
  fun_prop

theorem markJet_cont (n p:ℕ):
    Continuous (fun v:Rows n p × RankPlane p=>markJet v.2 v.1):=by
  have e:(fun v:Rows n p × RankPlane p=>markJet v.2 v.1)=
      fun v=>scatterPhase v.2 v.1 * evenPolynomial 1 v.1 v.2 - gaussOsc v.2 v.1:=by
    funext v
    rw [markJet,evenPolynomial,gaussOsc]
    ring
  rw [e]
  exact (tilt_cont n p).sub (gaussOsc_cont n p)

theorem evenDiff_cont (n p:ℕ):
    Continuous (fun v:Rows n p × RankPlane p=>evenDiff v.2 v.1):=by
  unfold evenDiff
  refine Continuous.sub ?_ (gaussOsc_cont n p)
  unfold rawOsc planePair point flipNum rawFeature
  fun_prop

theorem evenDiff_envelope (u:RankPlane p) (x:Rows n p):
    ‖evenDiff u x‖≤2:=by
  have gs:‖gaussCF x u‖≤1:=by
    rw [gaussCF,norm_prod]
    exact Finset.prod_le_one (fun _ _=>norm_nonneg _) fun i _=>normal_norm _
  refine (norm_sub_le ..).trans ?_
  rw [norm_div,Complex.norm_ofNat,gaussOsc,norm_mul,scatterPhase_sum,
    Complex.norm_exp_ofReal_mul_I,one_mul]
  have t:=norm_add_le (rawOsc u x) (rawOsc (flipNum u) x)
  simp only [rawOsc,Complex.norm_exp_ofReal_mul_I] at t ⊢
  linarith only [gs,t]

variable [NeZero p] [NeZero n]

theorem markJet_envelope (z:RankPlane p) (x:Rows n p):
    ‖markJet z x‖≤((n.choose 1:ℝ)+(n.choose 2:ℝ))*shieldAll x*freqAmp z^12:=by
  rw [markJet,norm_mul,scatterPhase_sum,Complex.norm_exp_ofReal_mul_I,one_mul]
  refine (norm_add_le ..).trans ((add_le_add (armEnvelope x z _ (Or.inl rfl))
    (armEnvelope x z _ (Or.inr rfl))).trans_eq ?_)
  ring

#print axioms markJet_cont
#print axioms evenDiff_cont
#print axioms markJet_envelope
#print axioms evenDiff_envelope
end SelfNormalized.TwoRunBounds.Pop
end
