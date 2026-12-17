import SpectralRankCharts
import CanonicalRankSymbol
import UniformPositiveFit
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification EmpiricalGaussian CubeDensityChart EmpiricalCube CubeTensorMoments
open EmpiricalPrice (spectralClass gram_factorOf factorOf ps_of_spectrum)
open PolynomialBandShift (Frame)

theorem universal_rank_jet {p:ℕ}[NeZero p]{κ K η B:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η){s:Entries p×ℝ}
    (hs:s∈spectralClass p κ K η B)(r:ℕ):
    ContDiffAt ℝ r universalScalar s ∧ (∀i,ContDiffAt ℝ r (fun z=>universalFourth z i) s) ∧
    (∀i j,ContDiffAt ℝ r (fun z=>universalPair z i j) s):=by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    let R:=Matrix.of s.1
    have sy:R.transpose=R:=by ext i j;exact hs.2.2.1 j i
    let A:=factorOf R
    have fac:A*A.transpose=R:=gram_factorOf R (ps_of_spectrum R sy kp.le hs.2.2.2.2)
    have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact hs.2.2.2.1 i
    have sp:spectrum (A*A.transpose) κ K:=fac ▸ hs.2.2.2.2
    have z:=gram_correlation_chart kp Kp ep hs.2.1 A dg sp
    rw [fac] at z
    let K':Set (Entries (p+1)×ℝ):={s}
    let q:=scatterRadius (p+1)
    let f:=fun t:Entries (p+1)×ℝ=>fun _:Fin 1=>q t
    have qs:0<q s:=by rw [show q s=factorRadius A s.2 from z.2.2.2.2.1];exact z.2.2.2.1
    have rg:∀v∈K',ContDiffAt ℝ (r+6+1:ℕ) f v:=by
      intro v hv;have e:v=s:=Set.mem_singleton_iff.mp hv;subst v
      exact contDiffAt_pi.mpr (fun _=>z.2.2.2.2.2 _)
    obtain ⟨g,V,c,C,D,op,inc,eqg,cp,gd,bd,cut⟩:=positive_fit_extension K' isCompact_singleton (r+6) f rg
      (fun v hv j=>by rw [show v=s from Set.mem_singleton_iff.mp hv];exact qs)
    let q':=fun v:Entries (p+1)×ℝ=>g v 0
    have sm:ContDiff ℝ (r+6+1:ℕ) q':=(contDiff_apply ℝ ℝ (0:Fin 1)).comp gd
    have hV:s∈V:=inc (Set.mem_singleton _)
    have germ:q'=ᶠ[𝓝 s]q:=by filter_upwards [op.mem_nhds hV] with t ht;exact congrFun (eqg ht) 0
    have ht:0<q' s:=cp.trans_le (bd s 0).1
    exact canonical_rank_smooth r (C+1) q' s z.2.1.ne' hs.2.2.2.1 z.2.2.1 sm.continuous
      (sm.contDiffAt.of_le (by exact_mod_cast Nat.le_succ (r+6))) ht ((bd s 0).2.trans_lt (lt_add_one C)) germ

def canonicalBias (p:ℕ):RankSymbol p:=familySymbol universalScalar universalFourth universalPair

theorem canonical_bias_scaled_chart {p:ℕ}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η):
    ∃C:ℝ,0<C ∧ ∀(P:RowLaw p){M:ℝ},0≤M→standardRows P→spectralBounds P κ K→momentBound P 6 M→
    ∀(n:ℕ)[NeZero n],ScaledRankChart (fun a=>canonicalBias p P a/(n:ℝ)) η (C*sqrt (ratePrice n M)):=
  family_scaled_chart kp ep universalScalar universalFourth universalPair (fun s hs=>universal_rank_jet kp Kp (half_pos ep) hs 2)

theorem raw_primitive_of_rectangle_rate {p k:ℕ}[NeZero p](F:Frame p k 4){D κ K b ρ η:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)
    (rect:∃A C:ℝ,0<A ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),NativeClass F D κ K b ρ A n M P→
       ∀a∈Icc (η/2) (1-η/2),|rectangleMass P n (cube (factorRadius (canonicalFactor P) a))-(a+sectionTwoSymbol P a/(n:ℝ))|≤C*ratePrice n M):
    RawPrimitive F (canonicalBias p) D κ K b ρ η:=by
  obtain ⟨A,C,ap,cp,rect⟩:=rect
  obtain ⟨H,hp,raw⟩:=raw_family_scaled_chart (p:=p) kp Kp ep
  obtain ⟨L,lp,bias⟩:=canonical_bias_scaled_chart (p:=p) kp Kp ep
  let U:=max C (max H L)
  refine ⟨A,U,ap,cp.trans_le (le_max_left ..),?_⟩
  filter_upwards [rect] with n hn
  intro _ P M cls
  have hP:0≤ratePrice n M:=by unfold ratePrice;have hm:=cls.nonnegative;positivity
  refine ⟨fun a ha=>(hn P M cls a ha).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hP),?_,?_⟩
  · exact (raw P cls.nonnegative cls.unit cls.spectrum cls.moment n).enlarge
      (mul_le_mul_of_nonneg_right ((le_max_left H L).trans (le_max_right ..)) (sqrt_nonneg _))
  · exact (bias P cls.nonnegative cls.unit cls.spectrum cls.moment n).enlarge
      (mul_le_mul_of_nonneg_right ((le_max_right H L).trans (le_max_right ..)) (sqrt_nonneg _))

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.raw_primitive_of_rectangle_rate
