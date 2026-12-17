import SelfNormalized.Section822Rotate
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
variable {s H T:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}

def ready (n:ℕ) (h:Vec p→ℝ) (H T s:ℝ) (j:Fin p) :=
  {x:Rows n p| (∀i,x i∈safe h T) ∧ motion h x≤s/2 ∧ (∀i,|x i j|≤H)}
def line (h:Vec p→ℝ) (s:ℝ) (x:Rows n p) (j:Fin p) (w:ℝ) :=
  motion h x + (w*(∑i,x i j)/√n - s/2*(coordinateEmpiricalSquare j x - 1))

theorem ready_meas (n:ℕ) (hm:Measurable h) (H T s:ℝ) (j:Fin p) :
    MeasurableSet (ready n h H T s j) := by
  unfold ready
  simp only [Set.setOf_and,Set.setOf_forall]
  exact (MeasurableSet.iInter fun i=>(measurable_pi_apply i) (safe_meas hm T)).inter
    ((measurableSet_le (motion_meas n hm) measurable_const).inter
      (MeasurableSet.iInter fun i=>measurableSet_le
        (((measurable_pi_apply j).comp (measurable_pi_apply i)).abs) measurable_const))

theorem line_meas (n:ℕ) (hm:Measurable h) (s w:ℝ) (j:Fin p):
    Measurable (fun x:Rows n p=>line h s x j w) := by
  have m:=motion_meas n hm
  unfold line coordinateEmpiricalSquare;fun_prop

open Classical in
def mark (h:Vec p→ℝ) (H T s:ℝ) (x:Rows n p) : Vec p := fun j=>
  if x∈ready n h H T s j then
    if s<line h s x j 1 then s+1 else
      if s<line h s x j (-1) then -(s+1) else 0
  else 0

theorem mark_meas (n:ℕ) (hm:Measurable h) (H T s:ℝ) (j:Fin p) :
    Measurable (fun x:Rows n p=>mark h H T s x j) := by
  unfold mark
  exact Measurable.ite (ready_meas n hm H T s j)
    (Measurable.ite (measurableSet_lt measurable_const (line_meas n hm s 1 j))
      measurable_const (Measurable.ite (measurableSet_lt measurable_const
        (line_meas n hm s (-1) j)) measurable_const measurable_const)) measurable_const

theorem mark_equiv (x:Rows n p) (h:Vec p→ℝ) (H T:ℝ) (sn:0≤s) (j:Fin p) (o:Bool) :
    s<pm o * mark h H T s x j ↔ x∈ready n h H T s j ∧ s<line h s x j (pm o) := by
  by_cases q:x∈ready n h H T s j
  · have b:0≤coordinateEmpiricalSquare j x:=by unfold coordinateEmpiricalSquare;positivity
    have le:line h s x j 1+line h s x j (-1)≤2*s:=by
      unfold line;rw [neg_mul,neg_div,one_mul];linarith only [q.2.1,mul_nonneg sn b]
    have bad : s<line h s x j 1 → ¬s<line h s x j (-1):=by intro u v;linarith
    have no:¬s< -(s+1):=by linarith
    have yes:s<s+1:=by linarith
    cases o <;> by_cases t:s<line h s x j 1 <;> by_cases u:s<line h s x j (-1) <;>
      simp [mark,q,t,u,pm,no,yes,not_lt_of_ge sn] <;> linarith
  · simp [mark,q,not_lt_of_ge sn]

end OrdinaryWildThreeHalves.EvenFit.Signed
