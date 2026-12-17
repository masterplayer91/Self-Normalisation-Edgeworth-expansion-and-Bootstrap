import FiniteCenterIdentity
import SixthContractionBound
import Mathlib.Data.Nat.Choose.Cast
open Real Set Filter MeasureTheory Finset Matrix
open scoped Topology BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
set_option maxHeartbeats 500000

theorem binomial_two_rank {n:ℕ}[NeZero n]{h:ℝ}(sc:(n:ℝ)*h^2=1):
    let z:=h^2
    let t:ℝ:=(n.choose 2:ℝ)*h^6
    t∈Icc 0 z ∧ 2*t=z-z^2:=by
  intro z t
  have nn:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  have z0:0≤z:=sq_nonneg _
  have tp:0≤t:=by dsimp [t];positivity
  have e:2*t=z-z^2:=by
    dsimp only [t,z]
    rw [Nat.cast_choose_two]
    have h2:h^2=(n:ℝ)⁻¹:=by field_simp [nn];linarith only [sc]
    have h6:h^6=(h^2)^3:=by ring
    rw [h6,h2];field_simp;ring
  exact ⟨⟨tp,by linarith only [e,tp,sq_nonneg z]⟩,e⟩

/-- The last binomial factor contributes exactly minus one cubic-moment
contraction times z². This finite-sample price is uniform over a compact
family of coefficient tensors. -/
theorem uniform_finite_correction {p:ℕ}[NeZero p]{E:Type*}[TopologicalSpace E](K:Set E)(hk:IsCompact K)
    (g:E→Slots p 3→Slots p 3→ℝ)(gc:∀i j,ContinuousOn (fun e=>g e i j) K):
    ∃B:ℝ,0<B ∧ ∀e∈K,∀(P:RowLaw p){M:ℝ},0≤M→momentBound P 6 M→∀(c:ℝ)(k:Tensor p 4)(z t:ℝ),2*t=z-z^2→
       |finiteCorrection P c k (g e) z t-z*(c+lin k (moment P 4)+bil (g e) (moment P 3) (moment P 3))|≤B*(1+M)*z^2:=by
  let s:=fun e=>∑i,∑j,|g e i j|
  have co:ContinuousOn s K:=continuousOn_finset_sum _ (fun i _=>continuousOn_finset_sum _ (fun j _=>(gc i j).abs))
  obtain ⟨L,b⟩:=hk.exists_bound_of_continuousOn co
  let B:=1+|L| *(p:ℝ)
  have bp:0<B:=by dsimp [B];positivity
  refine ⟨B,bp,?_⟩
  intro e he P M mp mom c k z t et
  let y:=bil (g e) (moment P 3) (moment P 3)
  have se:0≤s e:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>abs_nonneg _))
  have sb:s e≤|L|:=by simpa only [Real.norm_eq_abs,abs_of_nonneg se] using (b e he).trans (le_abs_self L)
  have lo:|y|≤|L| *((p:ℝ)*M):=(cubic_contraction_abs P mom _).trans (mul_le_mul_of_nonneg_right sb (by positivity))
  have eq:finiteCorrection P c k (g e) z t-z*(c+lin k (moment P 4)+y)= -(z^2)*y:=by
    unfold finiteCorrection;change z*c+z*lin k (moment P 4)+(2*t)*y-z*(c+lin k (moment P 4)+y)=_
    rw [et];ring
  rw [eq,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
  have price:=mul_le_mul_of_nonneg_left lo (sq_nonneg z)
  dsimp only [B];nlinarith only [price,sq_nonneg z,mul_nonneg mp (sq_nonneg z),mul_nonneg (mul_nonneg (abs_nonneg L) (Nat.cast_nonneg (α:=ℝ) p)) (sq_nonneg z)]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_finite_correction
