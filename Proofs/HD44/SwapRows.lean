import HD44.AffineStrip
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Accept
open Mill Window
open Wild45 (phi)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {Q : Fin n → ProbabilityMeasure E} {G : Fin n → Set E} {S : Finset (Fin n)}
open scoped Classical

def draw (A : Set E) (x y : E) : E := if x ∈ A ∧ y ∈ A then y else x
def mix (G : Fin n → Set E) (x y : Fin n → E) := fun i => draw (G i) (x i) (y i)

theorem draw_m {A : Set E} (ma : MeasurableSet A) :
    Measurable (fun z : E × E => draw A z.1 z.2) :=
  Measurable.ite ((measurable_fst ma).inter (measurable_snd ma)) measurable_snd measurable_fst

theorem draw_mp (μ : Measure E) [IsProbabilityMeasure μ] {A : Set E} (ma : MeasurableSet A) :
    MeasurePreserving (fun z : E × E => draw A z.1 z.2) (μ.prod μ) μ := by
  let S := A ×ˢ A
  have ms : MeasurableSet S := ma.prod ma
  have m : Measurable (fun z : E × E => draw A z.1 z.2) := draw_m ma
  refine ⟨m,?_⟩
  ext U hu
  rw [Measure.map_apply m hu]
  let V : Set (E × E) := Prod.fst ⁻¹' U
  let W : Set (E × E) := (fun z : E × E => draw A z.1 z.2) ⁻¹' U
  have r : W ∩ S = Prod.swap ⁻¹' (V ∩ S) := by
    ext z
    simp only [W,S,V,Set.mem_inter_iff,Set.mem_preimage,Set.mem_prod,Prod.fst_swap,Prod.snd_swap]
    unfold draw; split <;> tauto
  have c : W \ S = V \ S := by
    ext z
    simp only [W,S,V,Set.mem_diff,Set.mem_preimage,Set.mem_prod]
    unfold draw; split <;> tauto
  have eq : (μ.prod μ) (V ∩ S) = (μ.prod μ) (W ∩ S) := by
    rw [r]
    exact (Measure.measurePreserving_swap.measure_preimage
      (((measurable_fst hu).inter ms).nullMeasurableSet)).symm
  change (μ.prod μ) W = μ U
  rw [←measure_inter_add_diff W ms,←eq,c,measure_inter_add_diff V ms]
  have e : V = U ×ˢ (Set.univ : Set E) := by ext p;simp [V]
  rw [e,Measure.prod_prod,measure_univ,mul_one]

theorem mix_mp (Q : Fin n → ProbabilityMeasure E) (m : ∀ i, MeasurableSet (G i)) :
    MeasurePreserving (fun z => mix G z.1 z.2) ((indRows Q).prod (indRows Q)) (indRows Q) := by
  let R := fun i => (Q i:Measure E)
  have h := (measurePreserving_arrowProdEquivProdArrow E E (Fin n) R R).symm
  have v := measurePreserving_pi (fun i => (R i).prod (R i)) R
    (f:=fun i z => draw (G i) z.1 z.2) (fun i => draw_mp (R i) (m i))
  exact v.comp h

theorem mix_m (m : ∀ i, MeasurableSet (G i)) (x : Fin n → E) :
    Measurable (mix G x) :=
  measurable_pi_lambda _ fun i =>
    (draw_m (m i)).comp ((measurable_const (a:=x i)).prodMk (measurable_pi_apply i))

def active (G : Fin n → Set E) (x : Fin n → E) :=
  univ.filter (fun i => x i ∈ G i)

theorem active_mem (x : Fin n → E) (i : Fin n) : i ∈ active G x ↔ x i ∈ G i := by
  simp [active]

theorem stays {A : Set E} {x : E} (hx : x ∈ A) (y : E) : draw A x y ∈ A := by
  unfold draw; split_ifs with h; exact h.2;exact hx
end Accept
end HD44.Six
