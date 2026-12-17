import HD44.CovFactor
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

theorem projection_tail (h : Vec p) (an : 0 ≤ a) (u : c+a^2*dot h h/2 ≤ a*b) :
    (freq p).real {x | b < dot h x} ≤ exp (-c) := by
  let E := {x | b < dot h x}
  have me : MeasurableSet E := measurableSet_lt measurable_const (dot_meas _)
  have i := (mgf_int a h).1
  have z : (∫ _ in E,exp (c+a^2*dot h h/2) ∂freq p) ≤
      ∫ x in E,exp (a*dot h x) ∂freq p := by
    apply integral_mono_ae (integrable_const _) i.integrableOn
    filter_upwards [ae_restrict_mem me] with x hx
    exact exp_le_exp.mpr (u.trans (mul_le_mul_of_nonneg_left
      (show b < dot h x from hx).le an))
  have y := (z.trans (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => (exp_pos _).le) i)).trans_eq (mgf_int a h).2
  rw [setIntegral_const,smul_eq_mul] at y
  apply le_of_mul_le_mul_right _ (exp_pos (c+a^2*dot h h/2))
  rw [←exp_add,neg_add_cancel_left]
  exact y

theorem abs_tail (h : Vec p) (an : 0 ≤ a) (u : c+a^2*dot h h/2 ≤ a*b) :
    (freq p).real {x | b < |dot h x|} ≤ 2*exp (-c) := by
  have r := projection_tail ((-1:ℝ) • h) an
    (by simpa only [dot_scale,neg_mul_neg,one_mul] using u :
     c+a^2*dot ((-1:ℝ) • h) ((-1:ℝ) • h)/2 ≤ a*b)
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (projection_tail h an u) r))
  intro x hx
  simp only [Set.mem_setOf_eq,Set.mem_union,dot_left,neg_one_mul] at *
  rcases le_total 0 (dot h x) with u|u
  · rw [abs_of_nonneg u] at hx;exact Or.inl hx
  · rw [abs_of_nonpos u] at hx;exact Or.inr hx

def jitter (c M : ℝ) := 1 + c*M/2

theorem small_noise (ca : 0 ≤ c) (dp : 0 < r) (kn : 0 ≤ A)
    (sg : A*r^2*dot h h ≤ M) :
    (freq p).real {x | jitter c M / √r < |dot h x|} ≤ 2*exp (-(c*(A*r))) := by
  apply abs_tail h (by positivity : 0 ≤ c*A*r*√r)
  rw [mul_assoc (c*A*r) (√r) _,mul_div_cancel₀ _ (sqrt_pos.mpr dp).ne',
    mul_pow _ (√r),sq_sqrt dp.le,jitter]
  have u := mul_le_mul_of_nonneg_left sg (show 0 ≤ c^2*A*r by positivity)
  linarith only [u]

theorem all_noise (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ne : I.Nonempty)
    (sg : ∀ j,(I.card:ℝ)*(Dsize n p)^2*dot (G j-F j) (G j-F j) ≤ H) :
    (freq p).real (⋃ j,{x | jitter (massCost T κ + 7) H / √(Dsize n p) <
      |dot (G j-F j) x|}) ≤ goalRate n p * joint (table F q) I := by
  let k := (I.card:ℝ)
  let D := Dsize n p
  let C := massCost T κ
  have cn : 0 ≤ C := massCost_nn (zero_le_one.trans loc.Ap) kp.le
  have dp : 1 ≤ D := size_lb
  have dk : D ≤ k*D := le_mul_of_one_le_left (by linarith) (by unfold k;exact_mod_cast ne.card_pos)
  have bnd : (p:ℝ)*2 ≤ exp (2*(k*D)) := by
    rw [two_mul,exp_add]
    refine mul_le_mul ((pdim (n:=n) (p:=p)).trans (exp_le_exp.mpr dk)) ?_ (by norm_num) (exp_pos _).le
    linarith [add_one_le_exp (k*D)]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have y := sum_le_sum (s:=univ) fun j _ => small_noise
    (by linarith : 0 ≤ C + 7) (by linarith : 0 < D) (Nat.cast_nonneg _) (sg j)
  refine y.trans (le_trans ?_ (tiny_joint kp law fac loc ne))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right bnd (exp_pos _).le).trans_eq ?_
  rw [←exp_add];unfold C k D;congr 1;ring

end Counts
end HD44.Six
