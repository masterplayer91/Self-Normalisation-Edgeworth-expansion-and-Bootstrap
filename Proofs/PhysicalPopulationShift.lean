import AnalyticWidth
import AdmissibleNuisance
import NativeCorrectedCenter
import BinomialRankCorrection
open Real MeasureTheory Finset Set Filter
open scoped BigOperators Topology ContDiff Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open CubeDensityChart CubeTensorMoments Specification Experiments EmpiricalCube EmpiricalGaussian
open EmpiricalPrice (spectralClass spectralClass_compact)
open PolynomialBandShift (Frame)
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

def rankStep (n:ℕ):ℝ:=((sqrt (n:ℝ))⁻¹)^2
def rankPairWeight (n:ℕ):ℝ:=(n.choose 2:ℝ)*((sqrt (n:ℝ))⁻¹)^6

theorem rank_step_eq (n:ℕ):rankStep n=(n:ℝ)⁻¹:=by rw [rankStep,inv_pow,sq_sqrt (Nat.cast_nonneg n)]
theorem rank_step_limit:Tendsto rankStep atTop (𝓝 0):=by
  simp_rw [show rankStep=fun n:ℕ=>(n:ℝ)⁻¹ from funext rank_step_eq];exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop

theorem rank_weights {n:ℕ}[NeZero n]:rankPairWeight n∈Icc 0 (rankStep n) ∧ 2*rankPairWeight n=rankStep n-(rankStep n)^2:=
  binomial_two_rank (h:=(sqrt (n:ℝ))⁻¹) (by change (n:ℝ)*rankStep n=1;rw [rank_step_eq];exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)))

theorem coefficient_unit_scatter {p:ℕ}(s:FisherState p)(diag:∀i,s.1 i i=1)(c:Family0 p)(k:Family4 p)(g:Family33 p):
    toScatter0 c s=c s ∧ toScatter4 k s=k s ∧ toScatter33 g s=g s:=by
  have cor:corState s=s:=by
    refine Prod.ext ?_ rfl;funext i j;change s.1 i j/(sqrt (s.1 i i)*sqrt (s.1 j j))=s.1 i j;rw [diag,diag];simp
  have f {d:ℕ}(u:Slots p d):diagFactor s.1 u=1:=by simp [diagFactor,diag]
  exact ⟨by simp [toScatter0,cor],by funext i;simp [toScatter4,cor,f],by funext i j;simp [toScatter33,cor,f]⟩

def parentCenter {p:ℕ}(P:RowLaw p)(a:ℝ)(n:ℕ)(D:ℕ→PathDomain p→ℝ):ℝ:=
  finiteRankCenter D (rankCoupling P) Prod.fst (fun x=>(canonicalFactor P).mulVec x.2) (correl P) (rankStep n) (rankPairWeight n)

def correctedCenter {p k}(F:Frame p k 4){s:RankGeometry}{η:ℝ}{flag:Bool}(χ:AnalyticWidth F s η flag)
    (P:RowLaw p)(a:ℝ)(n:ℕ):ℝ:=
  parentCenter P a n (fun j=>leadingReference j χ.C χ.q (fun v=>(χ.f v).1) (fun v=>(χ.f v).2.1) (fun v=>(χ.f v).2.2) (bareNuisance (correl P,a)))

def uncorrectedCenter {p k}(F:Frame p k 4){s:RankGeometry}{η:ℝ}{flag:Bool}(χ:AnalyticWidth F s η flag)
    (P:RowLaw p)(a:ℝ)(n:ℕ):ℝ:=
  parentCenter P a n (fun j=>leadingReference j χ.C χ.q 0 0 0 (bareNuisance (correl P,a)))

theorem corrected_population_shift (p:ℕ){k:ℕ}(F:Frame (p+1) k 4){η:ℝ}(ep:0<η)(s:RankGeometry)(flag:Bool)(χ:AnalyticWidth F s η flag):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→spectralBounds P s.lower s.upper→
    ∀a∈Icc η (1-η),|correctedCenter F χ P a n-uncorrectedCenter F χ P a n+
      (sectionTwoSymbol P a+(if flag then canonicalBias (p+1) P a else 0))/(n:ℝ)|≤C*ratePrice n M:=by
  let K:=nuisanceClass (p+1) s.lower s.upper η
  let T:=spectralClass (p+1) s.lower s.upper η 1
  have kc:IsCompact K:=nuisance_class_compact s.lower_pos s.upper_pos ep
  have d(e)(he:e∈K):=nuisance_class_data s.lower_pos s.upper_pos ep he
  let c:=fun u=>(χ.f u).1;let k₄:=fun u=>(χ.f u).2.1;let g:=fun u=>(χ.f u).2.2
  have cs:ContDiff ℝ 7 c:=contDiff_fst.comp χ.smooth_f
  have ks(i):ContDiff ℝ 7 (fun u=>k₄ u i):=(contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_snd.comp χ.smooth_f))
  have gs(i j):ContDiff ℝ 7 (fun u=>g u i j):=(contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ _ i).comp (contDiff_snd.comp (contDiff_snd.comp χ.smooth_f)))
  obtain ⟨B,bp,full⟩:=native_corrected_center s.lower_pos s.upper_pos (half_pos ep) χ.C χ.q c k₄ g K kc
    (fun e he=>(d e he).2.1) (fun e he=>(d e he).2.2.2.2.2.2) (fun e he=>⟨(d e he).2.2.2.1,(d e he).2.2.2.2.1⟩)
    (fun e _=>(χ.radius _).1) (fun e _=>(χ.radius _).2)
    (fun e he=>by filter_upwards [χ.open_V.mem_nhds (χ.class_in_V (d e he).1)] with v hv;exact χ.agrees_q hv)
    χ.smooth_q cs ks gs
  refine ⟨B,bp,?_⟩
  filter_upwards [full] with n fn
  intro _ P M mp std mom sp a ac
  let R:=correl P;let u:FisherState (p+1):=(R,a)
  have model:=canonical_nuisance P s.lower_pos s.upper_pos ep ac std sp
  have be:=fn (bareNuisance u) model.2.1 P mp std mom (canonicalFactor P) model.2.2.1 model.2.2.1
  have fit:χ.f u=pulledFamilies (p+1) flag u:=χ.agrees_f (χ.class_in_V model.1)
  have ds:=coefficient_unit_scatter u (fun i=>(std i).2) (levelFamily0 (p+1) flag) (levelFamily4 (p+1) flag) (levelFamily33 (p+1) flag)
  have sing:c u+lin (k₄ u) (moment P 4)+bil (g u) (moment P 3) (moment P 3)= -sectionTwoSymbol P a-(if flag then canonicalBias (p+1) P a else 0):=by
    dsimp only [c,k₄,g];rw [fit];simp only [pulledFamilies,ds.1,ds.2.1,ds.2.2]
    exact level_family_identity flag P std mom sp s.lower_pos s.upper_pos (ep.trans_le ac.1) (ac.2.trans_lt (by linarith))
  change |correctedCenter F χ P a n-uncorrectedCenter F χ P a n-
    (c u+lin (k₄ u) (moment P 4)+bil (g u) (moment P 3) (moment P 3))/(n:ℝ)|≤B*(1+M)/(n:ℝ)^2 at be
  rw [sing,show -sectionTwoSymbol P a-(if flag then canonicalBias (p+1) P a else 0)= -(sectionTwoSymbol P a+(if flag then canonicalBias (p+1) P a else 0)) by ring,neg_div,sub_neg_eq_add] at be
  simpa only [ratePrice,mul_div_assoc] using be

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.corrected_population_shift
