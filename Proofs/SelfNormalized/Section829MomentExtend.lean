import SelfNormalized.Section828HighResult
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

/-- Pointwise control on the actual sample space, with distance measured
only by differences of the nonlinear empirical moments. -/
structure SampleLip (g:Rows n p→ℂ) (B:ℝ):Prop where
  bd : ∀x,‖g x‖≤B
  far : ∀x,B<‖nonlin x‖ → g x=0
  lip : ∀x y,‖g x-g y‖≤B*‖nonlin x-nonlin y‖

def extensionLoss:ℝ:=lipschitzExtensionConstant ℂ
theorem ext_pos:0<extensionLoss:=lipschitzExtensionConstant_pos ℂ

omit [NeZero n] [NeZero p] in
theorem SampleLip.extend {g:Rows n p→ℂ} (h:SampleLip g B) (bn:1≤B):
    ∃G:Moments p→ℂ, (∀x,G (nonlin x)=g x) ∧
      (∀v,2*B<‖v‖ → G v=0) ∧
      (∀v u,‖G v-G u‖≤extensionLoss*B*‖v-u‖) ∧
      (∀v,‖G v‖≤B+extensionLoss*B*(3*B)):=by
  classical
  have bp:0<B:=by linarith
  by_cases ex:∀x,g x=0
  · have:=ext_pos
    exact ⟨fun _=>0,fun x=>(ex x).symm,fun v _=>rfl,
      fun v u=>by rw [sub_self,norm_zero];positivity,fun v=>by rw [norm_zero];positivity⟩
  push_neg at ex
  obtain ⟨x₀,hx⟩:=ex
  have mn:‖nonlin x₀‖≤B:=le_of_not_gt fun l=>hx (h.far _ l)
  let Y:=nonlin (p:=p) (n:=n)
  let S:=Set.range Y ∪ {v|2*B<‖v‖}
  let G₀:=fun v=>if e:v∈Set.range Y then g e.choose else 0
  have eq(x):G₀ (Y x)=g x:=by
    have a:Y x∈Set.range Y:=⟨x,rfl⟩
    dsimp only [G₀]
    rw [dif_pos a]
    have le:=h.lip a.choose x
    change ‖_‖≤B*‖Y a.choose-Y x‖ at le
    rw [a.choose_spec,sub_self,norm_zero,mul_zero] at le
    exact sub_eq_zero.mp (norm_le_zero_iff.mp le)
  have zero(v)(hv:2*B<‖v‖):G₀ v=0:=by
    by_cases e:v∈Set.range Y
    · obtain ⟨x,rfl⟩:=e
      exact (eq x).trans (h.far x ((by linarith : B≤2*B).trans_lt hv))
    exact dif_neg e
  have pair(x v)(hv:2*B<‖v‖):‖G₀ (Y x)-G₀ v‖≤B*‖Y x-v‖:=by
    rw [eq,zero v hv,sub_zero]
    rcases le_or_gt ‖Y x‖ B with l|l
    · have z:=norm_sub_norm_le v (Y x)
      rw [norm_sub_rev] at z
      exact (h.bd x).trans (le_mul_of_one_le_right bp.le (by linarith))
    rw [h.far x l,norm_zero]; positivity
  have li:LipschitzOnWith ⟨B,bp.le⟩ G₀ S:=by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv u hu
    simp only [dist_eq_norm]
    rcases hv with ⟨x,rfl⟩|hv <;> rcases hu with ⟨y,rfl⟩|hu
    · rw [eq,eq];exact h.lip _ _
    · exact pair _ _ hu
    · rw [norm_sub_rev,norm_sub_rev v];exact pair _ _ hv
    · rw [zero v hv,zero u hu,sub_self,norm_zero];exact mul_nonneg bp.le (norm_nonneg _)
  obtain ⟨G,lip,same⟩:=li.extend_finite_dimension
  have ee(x):G (Y x)=g x:=(same (Or.inl (mem_range_self x))).symm.trans (eq x)
  have gg(v)(hv:2*B<‖v‖):G v=0:=(same (Or.inr hv)).symm.trans (zero _ hv)
  have bound(v u):‖G v-G u‖≤extensionLoss*B*‖v-u‖:=by
    simpa only [dist_eq_norm,NNReal.coe_mul,extensionLoss] using lip.dist_le_mul v u
  refine ⟨G,ee,gg,bound,?_⟩
  intro v
  have:=ext_pos
  rcases le_or_gt ‖v‖ (2*B) with hv|hv
  · have l:‖v-Y x₀‖≤3*B:=(norm_sub_le ..).trans (by change ‖v‖+‖nonlin x₀‖≤_;linarith)
    have d:‖G (Y x₀)‖≤B:=by rw [ee];exact h.bd _
    linarith only [norm_sub_norm_le (G v) (G (Y x₀)),d,bound v (Y x₀),
      mul_le_mul_of_nonneg_left l (by positivity:0≤extensionLoss*B)]
  rw [gg v hv,norm_zero];positivity

#print axioms SampleLip.extend

end SelfNormalized.TwoRunBounds.Pop
end
