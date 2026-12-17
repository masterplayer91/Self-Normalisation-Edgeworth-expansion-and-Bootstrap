import GaussianRadiusConcentration
noncomputable section
namespace SelfNormalized.RareScale
open MeasureTheory Filter Topology Set
open scoped Topology

variable {Ω:ℕ→Type*} [∀n,MeasurableSpace (Ω n)] (μ:∀n,Measure (Ω n)) [∀n,IsProbabilityMeasure (μ n)]
variable (q:ℕ→ℝ)

/-- Exceptional mass measured in units of the target tail probability. -/
def negligible (S:∀n,Set (Ω n)) := Tendsto (fun n=>(μ n).real (S n)/q n) atTop (𝓝 0)

def converges {E:Type*} [TopologicalSpace E] (X:∀n,Ω n→E) (a:E) :=
  ∀ U ∈ 𝓝 a, negligible μ q (fun n=>{ω|X n ω ∉ U})

variable {μ q}
theorem mono {S T:∀n,Set (Ω n)} (qq:∀n,0<q n) (h:negligible μ q T)
    (sub:∀ᶠ n in atTop,S n⊆T n) : negligible μ q S := by
  apply squeeze_zero' (Eventually.of_forall (fun n=>div_nonneg ENNReal.toReal_nonneg (qq n).le)) _ h
  filter_upwards [sub] with n hn
  exact div_le_div_of_nonneg_right (measureReal_mono hn) (qq n).le

theorem union {S T:∀n,Set (Ω n)} (qq:∀n,0<q n) (h:negligible μ q S)
    (g:negligible μ q T) : negligible μ q (fun n=>S n∪T n) := by
  have hh:=h.add g
  rw [add_zero] at hh
  apply squeeze_zero' (Eventually.of_forall (fun n=>div_nonneg ENNReal.toReal_nonneg (qq n).le)) _ hh
  filter_upwards with n
  change (μ n).real _ / _ ≤ _ / _ + _ / _
  rw [←add_div];exact div_le_div_of_nonneg_right (measureReal_union_le ..) (qq n).le

theorem deterministic {E:Type*} [TopologicalSpace E] {x:ℕ→E} {a:E} (h:Tendsto x atTop (𝓝 a)) :
    converges μ q (fun n _=>x n) a := by
  intro U hu
  apply tendsto_const_nhds.congr'
  filter_upwards [h hu] with n hn
  change x n ∈ U at hn
  change 0 = (μ n).real {ω:Ω n|x n ∉ U}/q n
  simp [hn]

theorem map {E F:Type*} [TopologicalSpace E] [TopologicalSpace F] {X:∀n,Ω n→E}
    {a:E} {f:E→F} (h:converges μ q X a) (hf:ContinuousAt f a) :
    converges μ q (fun n ω=>f (X n ω)) (f a) := fun U hu=>h (f ⁻¹' U) (hf hu)

theorem product {E F:Type*} [TopologicalSpace E] [TopologicalSpace F]
    (qq:∀n,0<q n) {X:∀n,Ω n→E} {Y:∀n,Ω n→F} {a:E} {b:F}
    (h:converges μ q X a) (g:converges μ q Y b) :
    converges μ q (fun n ω=>(X n ω,Y n ω)) (a,b) := by
  intro U hu
  obtain ⟨V,hv,W,hw,sub⟩:=mem_nhds_prod_iff.mp hu
  apply mono qq (union qq (h V hv) (g W hw))
  filter_upwards with n ω out
  by_contra! hyp
  apply out;apply sub
  simpa only [Set.mem_union,Set.mem_setOf_eq,not_or,not_not] using hyp

theorem of_metric {E:Type*} [PseudoMetricSpace E] (qq:∀n,0<q n) {X:∀n,Ω n→E} {a:E}
    (h:∀ε:ℝ,0<ε→negligible μ q (fun n=>{ω|ε≤dist (X n ω) a})) : converges μ q X a := by
  intro U hu
  obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp hu
  apply mono qq (h ε ep)
  filter_upwards with n ω out
  change ε≤dist (X n ω) a
  exact le_of_not_gt (fun hi=>out (sub (Metric.mem_ball.mpr hi)))

end SelfNormalized.RareScale
