import HD44.ScatterChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {l : Labels ι p} {hw : Weight ν} {b : Base ι} {a : Tensor ι n}
  {Ω : Type} [MeasurableSpace Ω] {X : Ω → Vec n}

def freeChart (Y : Rows n p) (l : Labels ι p) (S : Finset (Fin n)) (B : ℝ) :=
  {w : Vec n | within (B+128) (baseY Y l S w)}

def resampled (Y : Rows n p) (l : Labels ι p) (S : Finset (Fin n)) (B : ℝ)
    (r t : ι → ℝ) (u : Vec n) (z : Vec n × Vec n) :=
  if z.1 ∈ freeChart Y l S B then signal Y l r t u (splice S z.1 (clip4 z.2)) else 0

theorem resampled_meas (Y : Rows n p) (l : Labels ι p) (S : Finset (Fin n)) (B : ℝ)
    (r t : ι → ℝ) (u : Vec n) : Measurable (resampled Y l S B r t u) := by
  have me : MeasurableSet (freeChart Y l S B) :=
    (within_meas _).preimage (base_meas Y l S)
  have mc : Measurable (clip4 (n:=n)) := by unfold clip4; fun_prop
  exact Measurable.ite (me.preimage measurable_fst) ((signal_meas Y l r t u).comp
    ((splice_meas S).comp (measurable_fst.prodMk (mc.comp measurable_snd)))) measurable_const

theorem resampled_bdd (bp : 0 ≤ B)
    (sel : ∀ j d, ∑ i ∈ S, |arr Y l j d i| ≤ 8) (r t : ι → ℝ) (u : Vec n)
    (z : Vec n × Vec n) :
    ‖resampled Y l S B r t u z‖ ≤ withinCost (B+256) r := by
  unfold resampled
  split
  next h =>
    have e := bounded_slots sel (clipped z.2) (show within (B+128) (baseY Y l S z.1) from h)
    rw [show B+128+128 = B+256 by ring] at e
    unfold signal
    rw [splice_slots]
    exact bound_exp (by linarith) e _ _
  · exact norm_zero.trans_le (exp_pos _).le

theorem splice_signal (Y : Rows n p) (l : Labels ι p) (S : Finset (Fin n))
    (r t : ι → ℝ) (u w v : Vec n) :
    signal Y l r t u (splice S w v) =
      Complex.exp (((∑ i ∈ Sᶜ,u i * w i : ℝ) : ℂ)*Complex.I) *
        active (arr Y l) (baseY Y l S w) S r t u v := by
  have e : ∑ i,u i * splice S w v i = (∑ i ∈ S, u i*v i) + ∑ i ∈ Sᶜ, u i*w i := by
    rw [←sum_add_sum_compl S (fun i => u i * splice S w v i)]
    exact congrArg₂ (· + ·) (sum_congr rfl (fun i h => by simp [splice,h]))
      (sum_congr rfl (fun i h => by simp [splice,mem_compl.mp h]))
  unfold signal active pair
  rw [e,splice_slots,←Complex.exp_add]
  push_cast;ring_nf

theorem conditioned (hv : ν = W₁ ∨ ν = W₂)
    (dec : ∀ b : Base ι, within (B+128) b →
      ‖∫ v,active (arr Y l) b S r t u v ∂rows ν hw α‖ ≤ exp (-L)) (w : Vec n) :
    ‖∫ v,resampled Y l S B r t u (w,v) ∂rows ν hw α‖ ≤ exp (-L) := by
  by_cases ok : w ∈ freeChart Y l S B
  · have eq : (∫ v,resampled Y l S B r t u (w,v) ∂rows ν hw α) =
        Complex.exp (((∑ i ∈ Sᶜ,u i * w i : ℝ) : ℂ)*Complex.I) *
          ∫ v,active (arr Y l) (baseY Y l S w) S r t u v ∂rows ν hw α := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [supported hw hv α] with v h
      simpa only [resampled,ok,if_true,clip_id h] using splice_signal Y l S r t u w v
    rw [eq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact dec _ ok
  · simp [resampled,ok,(exp_pos _).le]

theorem averaged (hv : ν = W₁ ∨ ν = W₂) (bp : 0 ≤ B)
    (sel : ∀ j d, ∑ i ∈ S, |arr Y l j d i| ≤ 8)
    (dec : ∀ b : Base ι, within (B+128) b →
      ‖∫ v,active (arr Y l) b S r t u v ∂rows ν hw α‖ ≤ exp (-L)) :
    ‖∫ z, resampled Y l S B r t u z ∂(rows ν hw α).prod (rows ν hw α)‖ ≤ exp (-L) := by
  have m := resampled_meas Y l S B r t u
  rw [integral_prod _ (complex_bdd (μ:=(rows ν hw α).prod (rows ν hw α)) m (resampled_bdd bp sel r t u))]
  simpa using norm_integral_le_of_norm_le_const (μ:=rows ν hw α) (ae_of_all _ (conditioned hv dec))

end Cubic
end Uniform
end HD44.Six
