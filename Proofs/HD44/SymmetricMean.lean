import HD44.LocalCore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

theorem reflect : MeasurePreserving (fun x : Vec p => -x) (freq p) (freq p) := by
  have g : (gaussianReal 0 1).map (fun t : ℝ => -t) = gaussianReal 0 1 := by
    have v : (⟨(-1:ℝ)^2,sq_nonneg _⟩ : ℝ≥0) = 1 := by ext;norm_num
    simpa only [neg_one_mul,neg_zero,v,one_mul] using
      gaussianReal_map_const_mul (μ:=0) (v:=1) (-1)
  exact measurePreserving_pi (fun _ : Fin p => gaussianReal 0 1)
    (fun _ : Fin p => gaussianReal 0 1)
    (fun _ => show MeasurePreserving (fun t : ℝ => -t) _ _ from
      ⟨measurable_id.neg,g⟩)

def Central (E : Set (Vec p)) := ∀ x, -x ∈ E ↔ x ∈ E

theorem translation_even (me : MeasurableSet E) (ce : Central E) (z : Vec p) :
    translate E (-z) = translate E z := by
  have g := reflect (p:=p)
  unfold translate
  have e : MeasurableSet {x | -z+x ∈ E} := me.preimage (measurable_const.add measurable_id)
  have u := map_measureReal_apply (μ:=freq p) g.measurable e
  rw [g.map_eq] at u
  rw [u]
  congr 1
  ext x
  change -z + -x ∈ E ↔ z+x ∈ E
  rw [←neg_add,ce]

theorem parity (me : MeasurableSet E) (ce : Central E) (s : Safe B us) (z : Vec p) :
    mixed (translate E) us (-z) = (-1:ℝ)^us.length * mixed (translate E) us z := by
  induction us generalizing z with
  | nil => simpa only [mixed,List.length_nil,pow_zero,one_mul] using translation_even me ce z
  | cons h vs ih =>
    have ss : Safe B vs := fun g hg => s g (by simp [hg])
    have eq : (fun t : ℝ => mixed (translate E) vs (-z+(-t) • h)) =
        fun t : ℝ => (-1:ℝ)^vs.length * mixed (translate E) vs (z+t • h) := by
      funext t;rw [neg_smul,←neg_add,ih ss]
    have u := derivative me s (-z)
    have w := (derivative me s z).const_mul ((-1:ℝ)^vs.length)
    have v : HasDerivAt (fun t : ℝ => mixed (translate E) vs (-z+(-t) • h))
        (mixed (translate E) (h::vs) (-z) * (-1)) 0 := by
      have uu : HasDerivAt (fun t : ℝ => mixed (translate E) vs (-z+t • h))
          (mixed (translate E) (h::vs) (-z)) (-(0:ℝ)) := by simpa using u
      exact uu.comp 0 (hasDerivAt_id' (0:ℝ)).neg
    rw [eq] at v
    have a := v.unique w
    rw [List.length_cons,pow_succ];linarith only [a]

theorem odd_zero (me : MeasurableSet E) (ce : Central E) (s : Safe B us)
    (od : Odd us.length) : mixed (translate E) us 0 = 0 := by
  have w := parity me ce s 0
  rw [neg_zero,od.neg_one_pow] at w;linarith

def both (F : Mat p) (q : ℝ) (I : Finset (Fin p)) :=
  {x : Vec p | ∀ j ∈ I, q < |F.mulVec x j|}

theorem both_central (F : Mat p) (q : ℝ) (I : Finset (Fin p)) : Central (both F q I) := by
  intro x; simp [both,Matrix.mulVec_neg]
theorem both_meas (F : Mat p) (q : ℝ) (I : Finset (Fin p)) : MeasurableSet (both F q I) := by
  have e : both F q I = ⋂ j ∈ I,{x : Vec p | q < |F.mulVec x j|} := by
    ext;simp [both]
  rw [e];exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (obs_meas F j).abs

theorem both_odd (F : Mat p) (q : ℝ) (I : Finset (Fin p)) (s : Safe B us)
    (od : Odd us.length) : mixed (translate (both F q I)) us 0 = 0 :=
  odd_zero (both_meas _ _ _) (both_central _ _ _) s od

end Counts
end HD44.Six
