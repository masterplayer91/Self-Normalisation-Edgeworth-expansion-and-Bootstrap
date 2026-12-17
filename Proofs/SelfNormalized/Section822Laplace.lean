import SelfNormalized.Section822Trial
import SelfNormalized.Section822Integral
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

def wave (J:Fin k↪Fin p) (h:Vec p→ℝ) (H T s:ℝ) (a:Fin k→ℂ) (z:ℝ × Rows n p) :=
  (share J h H T z:ℂ)*Complex.exp (∑j,a j*(trial J s (motion h) z j:ℂ))
theorem wave_meas (n:ℕ) (J:Fin k↪Fin p) (hm:Measurable h) (H T s:ℝ) (a:Fin k→ℂ) :
    Measurable (wave (n:=n) J h H T s a) := by
  have u:=share_meas n J hm H T
  have v:=trial_meas J s (motion_meas n hm)
  unfold wave
  fun_prop

theorem wave_tensor [NeZero n] (J:Fin k↪Fin p) (h:Vec p→ℝ) (H T s:ℝ)
    (a:Fin k→ℂ) (ε:ℝ) (x:Rows n p) :
    wave J h H T s a (ε,x) = ((1/2:ℝ):ℂ) * tensor (fw (guard J h H T)
       (signedZ n ε a J) (shift n a s (logSize n p) J h)) x := by
  simp only [wave,share,trial_sum,Complex.exp_sum,tensor,fw]
  by_cases good:x∈retainAll n J h H T
  · rw [Set.indicator_of_mem good]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [Set.indicator_of_mem (show x i∈guard J h H T from good i)]
  · rw [Set.indicator_of_not_mem good,Complex.ofReal_zero,zero_mul]
    change ¬∀i,x i∈guard J h H T at good
    obtain ⟨i,hi⟩:=not_forall.mp good
    rw [prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem hi _),mul_zero]

theorem wave_int [NeZero n] (P:ProbabilityMeasure (Vec p)) (hm:Measurable h)
    (st:Strip n J h θ s H T B c) (t:Vec k) (he:ε^2=1) :
    Integrable (wave J h H T s (contour θ t)) (signedRows P n ε) := by
  have mi:Measurable (fun x:Rows n p=>(ε,x)):=by fun_prop
  rw [signedRows,integrable_map_measure (wave_meas _ _ hm _ _ _ _).aestronglyMeasurable mi.aemeasurable]
  have fl:cap (guard J h H T) (signedZ n ε (contour θ t) J)
      (shift n (contour θ t) s (logSize n p) J h) c :=by
    intro x good;rw [phase_real];exact st.upper ε he x good
  refine (integrable_const (‖((1/2:ℝ):ℂ)‖*(exp c)^n)).mono'
    ((wave_meas _ _ hm _ _ _ _).comp mi).aestronglyMeasurable (ae_of_all _ fun x=>?_ )
  simp only [Function.comp_apply,wave_tensor,norm_mul,tensor,norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (s:=univ) (fun i _=>norm_nonneg _) (fun (i:Fin n) _=>fw_le fl (x i))

end OrdinaryWildThreeHalves.EvenFit.Signed
