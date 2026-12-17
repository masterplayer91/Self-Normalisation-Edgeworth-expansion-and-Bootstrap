import SelfNormalized.Section822Restore
import SelfNormalized.Section822RankSignedCenter
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}
variable {F:Table p} {G T d:ℝ}

theorem both_center (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃r:ℝ,0<r ∧ ∀(p:ℕ)[NeZero p](P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) → r/rootDim p≤s ∧ η/4≤gaussianMaxCDF F (s-r/rootDim p):=by
  let W:=|2*localGaussianSlope U (η/2)|+1
  have wp:0<W:=by unfold W;positivity
  let r:=min 1 (η/2/W)
  have rp:0<r:=by unfold r;positivity
  refine ⟨r,rp,?_⟩
  intro p _ P F data fac s tc
  have pn:=root_pos p
  have nn:0≤r/rootDim p:=by positivity
  have e:r/rootDim p*√(logSize 1 p)=r:=by rw [←Moving.dim_eq,div_mul_cancel₀ _ pn.ne']
  have z:=Move.absolute_slope (n:=1) P F data fac up ep (by linarith) tc nn
    (e.le.trans (min_le_left ..)) (t:=s-r/rootDim p) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg nn])
  rw [e] at z
  have b:=z.trans ((mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) rp.le).trans
    (show W*r≤η/2 from (le_div_iff₀' wp).mp (min_le_right ..)))
  have ct:curve F (s-r/rootDim p)∈Icc (η/2) (1-η/2):=by
    constructor <;> linarith only [tc.1,tc.2,(abs_le.mp b).1,(abs_le.mp b).2]
  refine ⟨sub_nonneg.mp (radius_nonneg F (half_pos ep) ct),?_⟩
  exact (show η/4=η/2/2 by ring).le.trans (Move.central_abs F (half_pos ep) ct).1


theorem center_range (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃d u W:ℝ,0<d ∧ 0<u ∧ 1≤W ∧ ∀(n p:ℕ)[NeZero n][NeZero p](P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) → d/rootDim p≤s ∧ η/4≤gaussianMaxCDF F (s-d/rootDim p) ∧
      4≤u*s ∧ |s|≤W*√(logSize n p) := by
  obtain ⟨d,dp,cent⟩:=both_center (M:=M) (κ:=κ) up ep eu
  let R:=√(1+(One.lowDimension U η:ℝ))
  have rp:0<R:=by unfold R;positivity
  let W:=max 1 (gaussianSaddleCap (η/2))
  refine ⟨d,max 4 (4*R/d),W,dp,by positivity,le_max_left ..,?_⟩
  intro n p _ _ P F data fac s tc
  have w:=cent p P F data fac s tc
  have pos:=root_pos p
  have sn:0≤s:=(show 0≤d/rootDim p by positivity).trans w.1
  have g:=Move.central_abs F ep tc
  refine ⟨w.1,w.2,?_,(gaussian_central_absolute P F data fac (half_pos ep) (by linarith) g).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sqrt_nonneg _))⟩
  rcases le_total s 1 with low|high
  · have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
    have top:(p:ℝ)≤One.lowDimension U η:=Nat.cast_le.mpr (One.low_dimension data up ep F fac g.1 low)
    have l:rootDim p≤R:=Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos pp])
    have q:= (div_le_iff₀ pos).mp w.1
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) sn)
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    linarith only [q,mul_le_mul_of_nonneg_right l sn]
  · exact (le_mul_of_one_le_right (by norm_num: (0:ℝ)≤4) high).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) sn)

end OrdinaryWildThreeHalves.EvenFit.Signed
