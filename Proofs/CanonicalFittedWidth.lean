import ThreeClassPrepivot
import PopulationRawRankSymbol
import CanonicalRankSymbol
import MarginScales
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Classical Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart CubeTensorMoments EmpiricalGaussian EmpiricalOrdinary
open EmpiricalPrice (spectralClass spectralClass_compact factorOf gram_factorOf ps_of_spectrum)
open PolynomialBandShift (Frame)

def nativeBias {p}(P:RowLaw p)(a:ℝ):ℝ:=universalBias (correl P,a) P

def levelFamily0 (p:ℕ)(f:Bool):Family0 p:=fun s=> -rawFamily0 p s-(if f then universalScalar s else 0)
def levelFamily4 (p:ℕ)(f:Bool):Family4 p:=fun s i=> -rawFamily4 p s i-(if f then universalFourth s i else 0)
def levelFamily33 (p:ℕ)(f:Bool):Family33 p:=fun s i j=> -rawFamily33 p s i j-(if f then universalPair s i j else 0)

theorem level_family_identity {p:ℕ}[NeZero p](flag:Bool):SignedFamilies nativeBias flag (levelFamily0 p flag) (levelFamily4 p flag) (levelFamily33 p flag):=by
  intro P M κ K a st mo sp kp Kp ap au
  let η:=min a (1-a)
  have ep:0<η:=lt_min ap (sub_pos.mpr au)
  have ac:a∈Icc η (1-η):=⟨min_le_left ..,by linarith only [show η≤1-a from min_le_right ..]⟩
  have fourth:=Manuscript.marginalMomentLower P (by norm_num:0≤(4:ℝ)) (by norm_num:4≤(6:ℝ)) mo
  rw [canonical_section_two_symbol P kp Kp ep ac st sp fourth]
  cases flag <;> simp only [familySymbol,levelFamily0,levelFamily4,levelFamily33,nativeBias,universalBias,Bool.false_eq_true,if_false,if_true,sub_zero,
    lin,bil,neg_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib] <;>ring

theorem true_spectral_shapes {p:ℕ}{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η){s:Entries (p+1)×ℝ}
    (hs:s∈spectralClass (p+1) κ K η 1)(r:ℕ)(flag:Bool):
    (0<scatterRadius (p+1) s) ∧ ContDiffAt ℝ r (scatterRadius (p+1)) s ∧
    ContDiffAt ℝ r (toScatter0 (levelFamily0 (p+1) flag)) s ∧
    (∀i,ContDiffAt ℝ r (fun z=>toScatter4 (levelFamily4 (p+1) flag) z i) s) ∧
    (∀i j,ContDiffAt ℝ r (fun z=>toScatter33 (levelFamily33 (p+1) flag) z i j) s):=by
  let R:=Matrix.of s.1
  let A:=factorOf R
  have sy:R.transpose=R:=by ext i j;exact hs.2.2.1 j i
  have fac:A*A.transpose=R:=gram_factorOf R (ps_of_spectrum R sy kp.le hs.2.2.2.2)
  have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact hs.2.2.2.1 i
  have d(i):0<s.1 i i:=by rw [hs.2.2.2.1 i];norm_num
  have sp:spectrum (A*A.transpose) κ K:=fac ▸ hs.2.2.2.2
  have z:=gram_correlation_chart kp Kp ep hs.2.1 A dg sp
  rw [fac] at z
  have rad:0<scatterRadius (p+1) s:=z.2.2.2.2.1.symm ▸ z.2.2.2.1
  have qr(j:ℕ):ContDiffAt ℝ j (scatterRadius (p+1)) s:=z.2.2.2.2.2 j
  obtain ⟨q,qd,localQ⟩:=global_germ (qr (r+6))
  have qpos:0<q s:=(localQ.eq_of_nhds).symm ▸ rad
  have qa:=canonical_rank_smooth r (q s+1) q s z.2.1.ne' hs.2.2.2.1 z.2.2.1 qd.continuous qd.contDiffAt qpos (by linarith only) localQ
  have raw:=spectral_raw_symbol kp Kp ep hs r
  have eq:corState s=s:=by
    refine Prod.ext ?_ rfl;ext i j;change s.1 i j/(sqrt (s.1 i i)*sqrt (s.1 j j))=s.1 i j
    rw [hs.2.2.2.1 i,hs.2.2.2.1 j];simp
  refine ⟨rad,qr r,pull_coefficients_smooth r s d _ _ _ ?_ ?_ ?_⟩
  · rw [eq];cases flag
    · unfold levelFamily0;simpa only [Bool.false_eq_true,if_false,sub_zero] using raw.1.neg
    · exact raw.1.neg.sub qa.1
  · intro i;rw [eq];cases flag
    · simpa only [levelFamily4,Bool.false_eq_true,if_false,sub_zero] using (raw.2.1 i).neg
    · exact (raw.2.1 i).neg.sub (qa.2.1 i)
  · intro i j;rw [eq];cases flag
    · simpa only [levelFamily33,Bool.false_eq_true,if_false,sub_zero] using (raw.2.2 i j).neg
    · exact (raw.2.2 i j).neg.sub (qa.2.2 i j)

def nativeWidth {p k}(F:Frame p k 4)(flag:Bool)(z:EV k×(ℝ×ℝ)):Vec p:=
  qcalibratedWidth (scatterRadius p) (toScatter0 (levelFamily0 p flag)) (toScatter4 (levelFamily4 p flag))
    (toScatter33 (levelFamily33 p flag)) (packedChart F z)

theorem true_width_extension (p:ℕ){k:ℕ}(F:Frame (p+1) k 4)(r:ℕ){κ K η:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(flag:Bool):
    ∃(w:EV k×(ℝ×ℝ)→Vec (p+1))(O:Set (EV k×(ℝ×ℝ)))(c₀ C R:ℝ),IsOpen O ∧
      packedCoefficientClass F (spectralClass (p+1) κ K η 1) (1+sqrt k)⊆O ∧ EqOn w (nativeWidth F flag) O ∧
      0<c₀ ∧ ContDiff ℝ (r+1:ℕ) w ∧ (∀x j,c₀≤w x j ∧ w x j≤C) ∧ (∀x,R<‖x‖→∀j,w x j=1):=by
  have q u (hu:u∈spectralClass (p+1) κ K η 1):=true_spectral_shapes kp Kp ep hu (r+1) flag
  exact quartic_width_class F r _ (spectralClass_compact ..) (1+sqrt k) _ _ _ _
    (fun u hu i=>by rw [hu.2.2.2.1 i];norm_num) (fun u hu=>(q u hu).1) (fun u hu=>(q u hu).2.1)
    (fun u hu=>(q u hu).2.2.1) (fun u hu=>(q u hu).2.2.2.1) (fun u hu=>(q u hu).2.2.2.2)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.true_width_extension
#print axioms SelfNormalized.EmpiricalPrepivot.level_family_identity
