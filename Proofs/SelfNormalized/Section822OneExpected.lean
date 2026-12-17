import SelfNormalized.Section822OneCubic

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)

namespace Trilinear


/-- A deterministic integral identity together with its integrability proof. -/
structure Expected (μ:Measure (Vec n)) (f:Vec n→ℝ) (a:ℝ):Prop where
  int : Integrable f μ
  eq : (∫w,f w ∂μ)=a

variable {μ:Measure (Vec n)} {f g:Vec n→ℝ} {d e:ℝ}

theorem Expected.add (h:Expected μ f d) (j:Expected μ g e):
    Expected μ (fun w=>f w+g w) (d+e):=
  ⟨h.int.add j.int,by rw [integral_add h.int j.int,h.eq,j.eq]⟩

theorem Expected.mul (a:ℝ) (h:Expected μ f d):
    Expected μ (fun w=>a*f w) (a*d):=
  ⟨h.int.const_mul a,by rw [integral_const_mul,h.eq]⟩

theorem Expected.sum {ι:Type} {S:Finset ι} {f:ι→Vec n→ℝ} {a:ι→ℝ}
    (h:∀i,Expected μ (f i) (a i)):
    Expected μ (fun w=>∑i∈S,f i w) (∑i∈S,a i):=by
  refine ⟨integrable_finset_sum _ (fun i _=>(h i).int),?_⟩
  rw [integral_finset_sum _ (fun i _=>(h i).int)]
  exact sum_congr rfl fun i _=>(h i).eq

theorem Expected.const [IsProbabilityMeasure μ] (a:ℝ):Expected μ (fun _=>a) a:=
  ⟨integrable_const _,by simp⟩

theorem moment_expected (wt:weightClass ν B) (match3:Matches ν)
    (x:Rows n p) (j l r:Fin p):
    Expected (sample ν n) (fun w=>weightedMoment x w j l r) (∑i,c3 x j l r i):=by
  have hi(i:Fin n):Expected (sample ν n) (fun w=>w i^3) 1:=by
    refine ⟨coord_bdd_integrable (C:=B^3) (by fun_prop) ?_,?_⟩
    · filter_upwards [coord_ae wt.2.2 i] with w hw
      rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hw 3
    · have d:=Section813.pi_single (fun _:Fin n=>(ν:Measure ℝ)) i (fun y=>y^3)
      unfold sample
      rw [d]
      exact match3
  exact Expected.sum (f:=fun i w=>c3 x j l r i*w i^3) (fun i=>by simpa using Expected.mul (c3 x j l r i) (hi i))

end Trilinear

end OrdinaryWildThreeHalves.EvenFit.One
