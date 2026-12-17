import HD44.BlockSum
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

def select (n p : ℕ) : Finset (Finset (Fin p)) :=
  univ.filter (fun I => I.Nonempty ∧ I.card ≤ depth n)

def patch (P : RowLaw p) (Q : Mat p) (I : Finset (Fin p)) : Mat p :=
  fun i j => if i ∈ I ∧ j ∈ I then Q i j else correl P i j

theorem selected_nonempty (I : ↥(select n p)) : I.val.Nonempty :=
  (mem_filter.mp I.property).2.1

theorem patched (sy : Q.IsHermitian)
    (close : ∀ i j,(depth n:ℝ)*Dsize n p* |Q i j-correl P i j| ≤ R)
    (I : ↥(select n p)) :
    Chart P (patch P Q I.val) I.val (Dsize n p) R := by
  have dp := zero_le_one.trans (size_lb (n:=n) (p:=p))
  constructor
  · ext i j
    have e : Q j i = Q i j := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun sy i) j
    simp only [Matrix.conjTranspose_apply,star_trivial,patch,e,corr_symm P j i,and_comm (a:=j ∈ I.val)]
  intro i j
  constructor
  · intro h;simp [patch,h]
  unfold patch
  split
  · refine le_trans ?_ (close i j)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ dp
    exact_mod_cast (mem_filter.mp I.property).2.2
  · simp only [sub_self,abs_zero,mul_zero]
    exact le_trans (by positivity) (close i j)

/-- A simultaneous estimate for one fitted scatter matrix. No inverse or
positive lower spectral bound on the full fitted matrix is required.
The patches agree with Q on all coordinates appearing in each term. -/
theorem sparse_mean_price (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ)
    (loc : Location n p q T) (sy : Q.IsHermitian)
    (close : ∀ i j,(depth n:ℝ)*Dsize n p* |Q i j-correl P i j| ≤ R)
    (small : 2*R ≤ κ*Dsize n p) :
    ∃ G : ↥(select n p) → Mat p,
     (∀ (I : ↥(select n p)), ∀ i ∈ I.val, ∀ j ∈ I.val, (G I * (G I).transpose) i j = Q i j) ∧
     (∀ (I : ↥(select n p)) (σ : I.val → Bool) (t : Vec p) (j : Fin p) (js : List (Fin p)),
       HasDerivAt (fun u : ℝ => mixed (normalMass (G I) I.val σ t) (js.map basis) (u • basis j))
         (mixed (normalMass (G I) I.val σ t) ((j::js).map basis) 0) 0) ∧
     ∀ (m : ℕ) (s Z : ℝ), 0 ≤ Z →
       ∀ t : ∀ I : ↥(select n p), (I.val → Bool) → Vec p,
       (∀ I σ, ∀ j ∈ I.val, q-s/√(Dsize n p) ≤ t I σ j) →
       (∑ I : ↥(select n p), ∑ σ : I.val → Bool, ∑ js : Fin m → I.val,
         Z^I.val.card * |mixed (normalMass (G I) I.val σ (t I σ)) ((labelsOf I.val js).map basis) 0|) ≤
       blockPrice m T κ * price K T (expBase T κ R s Z) * √(Dsize n p)^m := by
  obtain ⟨F,fac⟩ := factor_exists kp.le law.spec
  let sys := fun I : ↥(select n p) => Classical.choice (system_exists kp law fac
    (selected_nonempty I) (patched sy close I) small)
  refine ⟨fun I => (sys I).G,?_,fun I => normal_derivative (sys I),?_⟩
  · intro I i hi j hj
    rw [(sys I).cov];exact if_pos ⟨hi,hj⟩
  · intro m s Z zn t h
    exact full_price kp ku law fac loc zn _ selected_nonempty _ sys t h m

end Counts
end HD44.Six
