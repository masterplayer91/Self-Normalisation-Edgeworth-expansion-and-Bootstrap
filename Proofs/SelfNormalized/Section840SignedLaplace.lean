import SelfNormalized.Section840SignedTrial
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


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


def movingWave (J:Fin k↪Fin p) (s:ℝ) (h:Vec p→ℝ) (H T:ℝ) (a:Fin k→ℂ) (x:Rows n p):=
  ((((retainAll n J h H T).indicator (fun _=>1:Rows n p→ℝ) x):ℝ):ℂ)*
    Complex.exp (∑j,a j*(movingEvent J s h x j:ℂ))

theorem moving_tensor [NeZero n] (J:Fin k↪Fin p) (s:ℝ) (h:Vec p→ℝ) (H T:ℝ)
    (a:Fin k→ℂ) (x:Rows n p):
    movingWave J s h H T a x=tensor (fw (guard J h H T)
       (signedZ n 1 a J) (shift n a s (logSize n p) J h)) x := by

  simp only [movingWave,movingEvent,trial_sum,Complex.exp_sum,tensor,fw]
  by_cases good:x∈retainAll n J h H T
  · rw [Set.indicator_of_mem good,Complex.ofReal_one,one_mul]
    apply prod_congr rfl
    intro i _
    rw [Set.indicator_of_mem (show x i∈guard J h H T from good i)]
  · rw [Set.indicator_of_not_mem good,Complex.ofReal_zero,zero_mul]
    change ¬∀i,x i∈guard J h H T at good
    obtain ⟨i,hi⟩:=not_forall.mp good
    rw [prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)]

#print axioms moving_tensor
end OrdinaryWildThreeHalves.EvenFit.Signed
