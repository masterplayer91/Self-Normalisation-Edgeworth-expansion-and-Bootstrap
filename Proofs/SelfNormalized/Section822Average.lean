import SelfNormalized.Section822Event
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

theorem event_law (P:ProbabilityMeasure (Vec p)) (n:ℕ) (o u:Orient p)
    (hm:Measurable h) (H T:ℝ) (sn:0≤s) (J:Finset (Fin p)) (ne:1≤J.card)
    {ε:ℝ} (e:∀i,pm (u i)=ε*pm (o i)) :
    (sample (law o P) n).real (hitSet n (idx J) (reflected o h) H T s ε) =
      (sample P n).real (exceed (reflect u ∘ mark h H T s) J s) := by
  have m:MeasurableSet (hitSet n (idx J) (reflected o h) H T s ε):=event_meas n (idx J) (hm.comp (reflect_meas o)) H T s ε
  have r:=map_measureReal_apply (sample_law o P n).measurable m (μ:=sample P n)
  rw [(sample_law o P n).map_eq,hit_equiv o u h H T sn J ne e] at r
  exact r

theorem absolute_law (P:ProbabilityMeasure (Vec p)) (n:ℕ) (hm:Measurable h) (H T:ℝ)
    (sn:0≤s) (J:Finset (Fin p)) (ne:1≤J.card) :
    (sample P n).real (exceed (modulus (mark h H T s)) J s) =
      avg (fun o:Orient p=>(2:ℝ)^J.card *
        stable n (law o P) (idx J) (reflected o h) H T s) := by
  let f:=fun u:Orient p=>(sample P n).real (exceed (reflect u ∘ mark h H T s) J s)
  rw [all_signs (sample P n) _ (mark_meas n hm H T s) J sn,avg_mul,avg_mul]
  congr 1
  refine (avg_pair f).symm.trans ?_
  apply congrArg avg;funext o
  rw [stable,event_law P n o o hm H T sn J ne (ε:=1) (by simp),
    event_law P n o (opposite o) hm H T sn J ne (ε:= -1) (by simp [pm_opp])]

end OrdinaryWildThreeHalves.EvenFit.Signed
