import HD44.FullScatter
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

variable {x : Rows n p}
theorem large_pair (R : ℝ) (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (g : Mill.design P M x) (sv : |s|=mu n p) (j k : Fin p) :
    (sample ν n).real {w | (coreBound n p M + R)*(1+B^2) ≤ fluctuations (rowcoef x s j k) w}
    ≤ exp (-R) := by
  refine noise_tail wt bp bn (a:=coreBound n p M) ?_ ?_ _
  · intro i
    rw [rowcoef,HD44.Six.pair,abs_mul,sv]
    exact prod_scale mu_pos core_id _ _
  have q := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    show rowcoef x s j k i ^2 ≤ mu n p ^2 *
      (core (Hcore n p) (x i j)^4 + core (Hcore n p) (x i k)^4)/2 from by
      rw [rowcoef,HD44.Six.pair,mul_pow,←sq_abs s,sv]
      nlinarith only [mul_nonneg (sq_nonneg (mu n p))
        (sq_nonneg ((core (Hcore n p) (x i j))^2-(core (Hcore n p) (x i k))^2))]
  rw [←Finset.sum_div,←mul_sum,sum_add_distrib,mul_add] at q
  linarith only [q,g.2.1 j,g.2.1 k]

theorem large_pairs (R : ℝ) (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (g : Mill.design P M x) :
    (sample ν n).real {w | ¬∀ j k, |fluctuations (rowcoef x (mu n p) j k) w| ≤ (coreBound n p M + R)*(1+B^2)} ≤ 2*(p:ℝ)^2*exp (-R) := by
  let E := fun s => ⋃ j, ⋃ k, {w | (coreBound n p M + R)*(1+B^2) ≤ fluctuations (rowcoef x s j k) w}
  have q (s) (sv : |s|=mu n p) : (sample ν n).real (E s) ≤
      p*(p*exp (-R)) := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (fun j _ =>
      (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun k _ =>
      large_pair R wt bp bn g sv j k).trans_eq (by simp : (∑ _k : Fin p, exp (-R)) =
        p*exp (-R))))).trans_eq (by simp))
  have d : 0 < mu n p := mu_pos
  refine (measureReal_mono ?_).trans ((measureReal_union_le (E (mu n p)) (E (-mu n p))).trans
    ((add_le_add (q _ (abs_of_pos d)) (q _ (by rw [abs_neg,abs_of_pos d]))).trans
      (?_)))
  · intro w hw
    by_contra hn
    apply hw
    intro j k
    have no (s) (h : w ∉ E s) : fluctuations (rowcoef x s j k) w < (coreBound n p M + R)*(1+B^2) :=
      lt_of_not_ge fun e => h (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨k,e⟩⟩)
    have eq : fluctuations (rowcoef x (-mu n p) j k) w =
         -fluctuations (rowcoef x (mu n p) j k) w := by
      simp only [fluctuations,rowcoef,HD44.Six.pair,neg_mul,sum_neg_distrib]
    have f := no (-mu n p) fun z => hn (Or.inr z)
    rw [eq] at f
    exact abs_le.mpr ⟨by linarith,(no _ fun z => hn (Or.inl z)).le⟩
  · apply le_of_eq; ring

theorem law_bound (hv : ν = W₁ ∨ ν = W₂) : ∀ᵐ z ∂(ν:Measure ℝ), |z| ≤ 4 := by
  rcases hv with rfl|rfl
  · exact support1
  · exact support2

theorem slot_chart (reg : Regular P M Y) (hw' : ∀ i, |w i| ≤ 4)
    (h : ∀ j k, |fluctuations (rowcoef Y (mu n p) j k) w| ≤
       (coreBound n p M + R)*(1+(4:ℝ)^2))
    (sc : mu n p * (coreBound n p M + R) ≤ 1)
    (j k : Fin p) : |noiseSlot Y w j k| ≤ 51 := by
  have id : mu n p * (gram (weighted (tiny Y) w) j k - gram (tiny Y) j k) =
      fluctuations (rowcoef Y (mu n p) j k) w := by
    unfold gram fluctuations rowcoef HD44.Six.pair weighted tiny
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intros;ring
  have z := mul_le_mul_of_nonneg_left (h j k) (mu_pos (n:=n) (p:=p)).le
  rw [←id,abs_mul,abs_of_pos mu_pos] at z
  have ht := mul_le_mul_of_nonneg_left (abs_sub_le
    (gram (weighted (trim Y) w) j k - gram (trim Y) j k)
    (gram (weighted (tiny Y) w) j k - gram (tiny Y) j k) 0) (sq_nonneg (mu n p))
  simp only [sub_zero,mul_add] at ht
  have hi (d : Fin p) : bigSquares Y d ≤ 1 := by
    have b := (Correction.radius_small reg d).trans reg.width
    unfold Correction.radius at b
    linarith [mul_nonneg (zero_le_one.trans (cm reg.mn)) (eps_pos (n:=n) (p:=p)).le]
  rw [noiseSlot,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [z,sc,ht,hi j,hi k,Counts.SparseRank.noise_tail_slots reg.rs Y hw' j k]

theorem chart_exception (wt : Weight ν) (hv : ν = W₁ ∨ ν = W₂)
    (reg : Regular P M Y) (l : Labels ι p) (sc : mu n p * (coreBound n p M + R) ≤ 1) :
    (sample ν n).real (chart Y l 51)ᶜ ≤ 2*(p:ℝ)^2*exp (-R) := by
  have h := law_bound hv
  refine (real_ae ?_).trans (large_pairs R wt (by norm_num) h reg.reg)
  filter_upwards [support_sample (n:=n) h] with w hw
  intro bad ok
  apply bad
  intro j d
  unfold realized
  cases l j d with
  | none => norm_num [atomValue]
  | some v => exact slot_chart reg (fun i => by rw [←hw i];exact cap_core (by norm_num) _) ok sc v.1 v.2

end Cubic
end Uniform
end HD44.Six
