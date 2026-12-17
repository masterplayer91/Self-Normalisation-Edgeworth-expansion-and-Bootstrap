import SelfNormalized.Section822Damp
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
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

def retainAll (n:ℕ) (J:Fin k→Fin p) (h:Vec p→ℝ) (H T:ℝ) :=
  {x:Rows n p | ∀i,x i∈guard J h H T}

theorem retain_meas (n:ℕ) (J:Fin k→Fin p) (hm:Measurable h) (H T:ℝ) :
    MeasurableSet (retainAll n J h H T) := by
  unfold retainAll;rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i=>(measurable_pi_apply i) (guard_meas J hm H T)

def share (J:Fin k→Fin p) (h:Vec p→ℝ) (H T:ℝ) (z:ℝ × Rows n p) :=
  (retainAll n J h H T).indicator (fun _=> (1/2:ℝ)) z.2

theorem share_meas (n:ℕ) (J:Fin k→Fin p) (hm:Measurable h) (H T:ℝ) :
    Measurable (share (n:=n) J h H T) :=
  (measurable_const.indicator (retain_meas n J hm H T)).comp measurable_snd

theorem share_le (J:Fin k→Fin p) (h:Vec p→ℝ) (H T:ℝ) (z:ℝ × Rows n p) :
    |share J h H T z|≤1/2 := by
  unfold share
  by_cases e:z.2∈retainAll n J h H T
  · rw [Set.indicator_of_mem e,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  · rw [Set.indicator_of_not_mem e,abs_zero];norm_num

theorem trial_sum [NeZero n] (x:Rows n p) (a:Fin k→ℂ) (ε:ℝ) (J:Fin k→Fin p)
    (s:ℝ) (h:Vec p→ℝ) :
    (∑j,a j*(trial J s (motion h) (ε,x) j:ℂ)) =
      ∑i,(signedZ n ε a J (x i)-shift n a s (logSize n p) J h (x i)) := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e(j:Fin k):trial J s (motion h) (ε,x) j=∑i,
      (ε*(x i (J j)/√n)-(s/2*(x i (J j)/√n)^2-(s/2+√(logSize n p)*h (x i))/n)) := by
    simp only [trial,motion,Motion.offset,coordinateEmpiricalSquare,div_pow,sq_sqrt np.le,
      sum_sub_distrib,←mul_sum,←sum_div,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp;ring
  simp only [e,Complex.ofReal_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  simp only [signedZ,shift,common,Z,Dq,linearWave,quadraticWave,rawBlockRow,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_natCast,
    mul_sum,sum_mul,sum_div,←sum_sub_distrib]
  apply sum_congr rfl;intro j _;ring

end OrdinaryWildThreeHalves.EvenFit.Signed
