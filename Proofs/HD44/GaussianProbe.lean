import HD44.Stencil44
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

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

variable {D : Rows m p}
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extra Gaussian factors realize the rank-one scatter shifts exactly.
The original Gaussian numerator retains its law throughout the probe. -/
def extendRows (D : Rows m p) (x y : Vec p) (s t : ℝ) : Rows (m+2) p :=
  Fin.cons (s • x) (Fin.cons (t • y) D)

theorem extended_gram (D : Rows m p) (x y : Vec p) (s t : ℝ) (i j : Fin p) :
    gram (extendRows D x y s t) i j = gram D i j + s^2*x i*x j + t^2*y i*y j := by
  simp only [gram,extendRows,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
  ring

theorem extended_norm (D : Rows m p) (x y : Vec p) (s t : ℝ) (i : Fin p) :
    columnNorm (extendRows D x y s t) i =
      √((columnNorm D i)^2 + (s*x i)^2 + (t*y i)^2) := by
  unfold columnNorm
  rw [sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [extendRows,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
  congr 1
  ring

theorem extend_meas {d : Ω → Rows m p} {X W : Ω → Vec p}
    (dm : Measurable d) (xm : Measurable X) (wm : Measurable W) (s t : ℝ) :
    Measurable fun z => extendRows (d z) (X z) (W z) s t := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases with
  | zero => simpa [extendRows] using (measurable_const (a:=s)).smul xm
  | succ j =>
    cases j using Fin.cases with
    | zero => simpa [extendRows] using (measurable_const (a:=t)).smul wm
    | succ k => simpa [extendRows] using (measurable_pi_apply k).comp dm

def probe (n : ℕ) (q a : ℝ) (D : Rows m p) (x y : Vec p) (s t : ℝ) : Sheet p :=
  let L := extendRows D x y s t
  fun I => (stdPi (Fin m)).real {z | ∀ j ∈ I,
    cut n L q a * columnNorm L j < |(∑ i,z i*D i j)+s*x j+t*y j|}

theorem probe_meas {d : Ω → Rows m p} {X W : Ω → Vec p}
    (dm : Measurable d) (xm : Measurable X) (wm : Measurable W)
    (s t : ℝ) (I : Finset (Fin p)) :
    Measurable fun z => probe n q a (d z) (X z) (W z) s t I := by
  let L := fun z => extendRows (d z) (X z) (W z) s t
  have lm : Measurable L := extend_meas dm xm wm s t
  have cm : Measurable fun z => cut n (L z) q a := (cut_meas n q a).comp lm
  have e : MeasurableSet {z : Ω × Vec m | ∀ j ∈ I,
      cut n (L z.1) q a * columnNorm (L z.1) j <
       |(∑ i,z.2 i*d z.1 i j)+s*X z.1 j+t*W z.1 j|} := by
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((cm.comp measurable_fst).mul (by unfold columnNorm;fun_prop)) (by fun_prop)
  exact (measurable_measure_prodMk_left (ν:=stdPi (Fin m)) e).ennreal_toReal

theorem probe_empty (D : Rows m p) (x y : Vec p) (s t : ℝ) :
    probe n q a D x y s t ∅ = 1 := by simp [probe]

def fourth (n : ℕ) (q a : ℝ) (D : Rows m p) (x : Vec p) :=
  activeLimit n (fun k I => delta4 (fun s => probe n q a D x 0 s 0 I) (mesh k))

def pairedThird (n : ℕ) (q a : ℝ) (D : Rows m p) (x y : Vec p) :=
  activeLimit n (fun k I => delta33 (fun s t => probe n q a D x y s t I) (mesh k))

theorem fourth_meas {d : Ω → Rows m p} {X : Ω → Vec p}
    (dm : Measurable d) (xm : Measurable X) (I : Finset (Fin p)) :
    Measurable fun z => fourth n q a (d z) (X z) I := by
  unfold fourth
  apply activeLimit_meas
  intro k J
  have h (s : ℝ) : Measurable fun z => probe n q a (d z) (X z) 0 s 0 J :=
    probe_meas dm xm measurable_const _ _ _
  unfold delta4
  exact ((((h _).add (h _)).sub (measurable_const.mul ((h _).add (h _)))).add
    (measurable_const.mul (h _))).div_const _

theorem third_meas {d : Ω → Rows m p} {X W : Ω → Vec p}
    (dm : Measurable d) (xm : Measurable X) (wm : Measurable W) (I : Finset (Fin p)) :
    Measurable fun z => pairedThird n q a (d z) (X z) (W z) I := by
  unfold pairedThird
  apply activeLimit_meas
  intro k J
  have h (s t : ℝ) : Measurable fun z => probe n q a (d z) (X z) (W z) s t J :=
    probe_meas dm xm wm _ _ _
  have aux (s : ℝ) : Measurable fun z =>
      delta3 (fun t => probe n q a (d z) (X z) (W z) s t J) (mesh k) :=
    (((h s _).sub (h s _)).sub (measurable_const.mul ((h s _).sub (h s _)))).div_const _
  exact (((aux _).sub (aux _)).sub (measurable_const.mul ((aux _).sub (aux _)))).div_const _

theorem fourth_empty (D : Rows m p) (x : Vec p) : fourth n q a D x ∅ = 0 := by
  apply activeLimit_empty
  intro k
  simp only [delta4,probe_empty];ring

theorem third_empty (D : Rows m p) (x y : Vec p) : pairedThird n q a D x y ∅ = 0 := by
  apply activeLimit_empty
  intro k
  simp [delta33,delta3,probe_empty]

end SparseRank
end Counts
end HD44.Six
