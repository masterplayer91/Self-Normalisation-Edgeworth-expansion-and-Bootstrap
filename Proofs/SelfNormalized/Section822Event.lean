import SelfNormalized.Section822Point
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

theorem event_meas (n:ℕ) (J:Fin k↪Fin p) (hm:Measurable h) (H T s ε:ℝ) :
    MeasurableSet (hitSet n J h H T s ε) := by
  unfold hitSet
  simp only [Set.setOf_and,Set.setOf_forall]
  apply (retain_meas n J hm H T).inter
  apply (measurableSet_le (motion_meas n hm) measurable_const).inter
  exact MeasurableSet.iInter fun j=>measurableSet_lt measurable_const
    (((measurable_pi_apply j).comp (trial_meas J s (motion_meas n hm))).comp
      (measurable_const.prodMk measurable_id))

theorem reflected_motion (o:Orient p) (h:Vec p→ℝ) (x:Rows n p):
    motion (reflected o h) (rows o x) = motion h x := by
  simp only [motion,Motion.offset,reflected,rows,Function.comp_apply,reflect_back]

theorem reflected_hit (o u:Orient p) (h:Vec p→ℝ) (x:Rows n p)
    (J:Finset (Fin p)) (j:Fin J.card) (s:ℝ) {ε:ℝ}
    (e:∀i,pm (u i)=ε*pm (o i)) :
    trial (idx J) s (motion (reflected o h)) (ε,rows o x) j =
      line h s x (idx J j) (pm (u (idx J j))) := by
  simp only [trial,line,reflected_motion,coordinateEmpiricalSquare]
  simp only [rows,reflect,
    mul_pow,pm_sq,one_mul,e,←mul_sum]
  ring

theorem hit_equiv (o u:Orient p) (h:Vec p→ℝ) (H T:ℝ) (sn:0≤s)
    (J:Finset (Fin p)) (ne:1≤J.card) {ε:ℝ} (e:∀i,pm (u i)=ε*pm (o i)) :
    rows (n:=n) o ⁻¹' hitSet n (idx J) (reflected o h) H T s ε =
      exceed (reflect u ∘ mark h H T s) J s := by
  ext x
  change ((rows o x ∈ retainAll n (idx J) (reflected o h) H T) ∧
    motion (reflected o h) (rows o x)≤s/2 ∧
    ∀j,s<trial (idx J) s (motion (reflected o h)) (ε,rows o x) j) ↔
    ∀j∈J,s<pm (u j)*mark h H T s x j
  rw [reflected_motion,←forall_idx J (fun j=>s<pm (u j)*mark h H T s x j)]
  simp_rw [mark_equiv x h H T sn,fun j=>reflected_hit o u h x J j s e]
  have keep:rows o x ∈ retainAll n (idx J) (reflected o h) H T ↔
      (∀i,x i∈safe h T) ∧ (∀i j, |x i (idx J j)|≤H):=by
    simp [retainAll,guard,rows,reflected,reflect_back,safe,forall_and,
      show ∀i j, |reflect o (x i) (idx J j)|=|x i (idx J j)| by simp [reflect,abs_mul]]
  rw [keep]
  constructor
  · rintro ⟨⟨a,b⟩,l,v⟩ j
    exact ⟨⟨a,l,fun i=>b i j⟩,v j⟩
  · intro f
    have l:Fin J.card:=⟨0,ne⟩
    exact ⟨⟨(f l).1.1,fun i j=>(f j).1.2.2 i⟩,(f l).1.2.1,fun j=>(f j).2⟩

end OrdinaryWildThreeHalves.EvenFit.Signed
