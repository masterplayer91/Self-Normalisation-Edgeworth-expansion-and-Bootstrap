import SelfNormalized.Section818Central
import SelfNormalized.Section818LinearResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
open SelfNormalized.WildCube (reference_level curve_mono wildCDF_mono fitted signedError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube.Observed.Calibration (Active calibration inactive_cdf)

def gramRank (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (c:ℝ) (x:Rows n p) (t:ℝ):=
  curve A t+contraction (priceTable n P A (keepColumns c x) t) (gramDiff P x)

theorem gram_rank_eq [NeZero n] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) (c:ℝ) (x:Rows n p) (t:ℝ):
    gramRank P A c x t=curve A t+
      (∑i,gramScore (priceTable n P A (keepColumns c x) t) P (x i))/(n:ℝ) :=by
  rw [gramRank,apply_rowwise];rfl

/-- A single set E handles every t in the rank window, including t chosen
after observing the rows. The score is independent of the multiplier law. -/
theorem gram_rank_crossing {η β u γ N:ℝ}
    (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8) (nn:1≤N):
    ∃ K d : ℝ, 0 < K ∧ 0 < d ∧ d≤η/2 ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, |curve A t-curve A s|≤d →
      0<t ∧ N * |wildCDF ν t x-gramRank P A c x t| < FineStrip.boundary s x :=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  have np:=zero_lt_one.trans_le nn
  obtain ⟨d,dp,du,loc⟩:=local_interval up ep h.eta_lt
  obtain ⟨C,c₁,main⟩:=full_CDF_crossing h cp cu (by linarith:1≤2*N)
  let J:=2*N*sumBudget U (η/2) (exp 1)
  have jn:0≤J:=by unfold J sumBudget;positivity
  obtain ⟨D,d₁,bd⟩:=lost_strip h.freq_pos h.gap_lo h.gap_hi h.moment up ep h.eta_lt cp cu jn
  refine ⟨C+D+1,d,by positivity,dp,du,?_⟩
  intro n p _ _ P A data fac s cent
  by_cases ru:rate n p≤1
  · obtain ⟨E,ee,out⟩:=main n p P A data fac s cent
    let F:={x:Rows n p|FineStrip.boundary s x≤J*(fraction c x+rate n p^2)}
    have ff:(sample P n).real F≤D*(logSize n p^3/n):=by
      rw [←rate_squared]
      exact bd n p P A (Move.design data) (single_gap zero_lt_one data) fac s cent
    have rn:0≤logSize n p^3/n:=by rw [←rate_squared];positivity
    refine ⟨E∪F,(measureReal_union_le ..).trans ((add_le_add ee ff).trans
      (by rw [←add_mul];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) rn)),?_⟩
    intro x hx t ht
    obtain ⟨ct,tp,near⟩:=loc p P A (Move.design data) fac s cent t ht
    have e₁:=out x (fun z=>hx (Or.inl z)) t tp ct near
    have free:J*(fraction c x+rate n p^2)<FineStrip.boundary s x:=lt_of_not_ge (fun z=>hx (Or.inr z))
    have fr:0≤fraction c x:=by unfold fraction;positivity
    obtain ⟨e,small,id⟩:=masked_response (Move.design data) A fac up (half_pos ep) ru tp.le ct (keepColumns c x)
    have f:adjustment P A c x t=contraction (priceTable n P A (keepColumns c x) t) (gramDiff P x)+e:=
      id c x rfl
    rw [f] at e₁
    have e₂:2*N* |e|<FineStrip.boundary s x:=by
      refine (mul_le_mul_of_nonneg_left small (by positivity:0≤2*N)).trans_lt ?_
      have w:=(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left fr:rate n p^2≤_) jn).trans_lt free
      convert w using 1;unfold J;ring
    refine ⟨tp,?_⟩
    have e₃:=mul_le_mul_of_nonneg_left (abs_add_le
      ((wildCDF ν t x-curve A t)-(contraction (priceTable n P A (keepColumns c x) t) (gramDiff P x)+e)) e) np.le
    rw [show ∀a b c d:ℝ, (a-b)-(c+d)+d=a-(b+c) by intros;ring] at e₃
    unfold gramRank
    linarith only [e₁,e₂,e₃]
  · refine ⟨Set.univ,measureReal_le_one.trans ?_,fun x hx=>False.elim (hx trivial)⟩
    rw [←rate_squared]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (le_of_not_ge ru))

end OrdinaryWildThreeHalves.EvenFit
