import HD44.ActualMeans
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

def labelsOf {m : ℕ} (I : Finset (Fin p)) (js : Fin m → I) : List (Fin p) :=
  List.ofFn fun i => (js i).val

def blockPrice (m : ℕ) (T κ : ℝ) := 11 * charge m T κ (2/κ) * (m.factorial:ℝ)
def expBase (T κ R s Z : ℝ) := 2 * Z * (exp 1)^2 * shiftBase T κ (R^2/κ) s

theorem block_price_nn (kp : 0 < κ) : 0 ≤ blockPrice m T κ := by
  have := cost_nn (by positivity : 0 ≤ 2/κ) m (massCost T κ)
  unfold blockPrice charge;positivity

theorem exp_base_nn (zn : 0 ≤ Z) : 0 ≤ expBase T κ R s Z := by
  unfold expBase shiftBase growth;positivity

theorem one_block (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ne : I.Nonempty) (zn : 0 ≤ Z)
    (sys : System F Q I (Dsize n p) R κ) (t : (I → Bool) → Vec p)
    (le : ∀ σ, ∀ j ∈ I, q-s/√(Dsize n p) ≤ t σ j) (m : ℕ) :
    (∑ σ : I → Bool, ∑ js : Fin m → I,
      Z^I.card * |mixed (normalMass sys.G I σ (t σ)) ((labelsOf I js).map basis) 0|) ≤
      blockPrice m T κ * √(Dsize n p)^m * cover (table F q) (expBase T κ R s Z) I := by
  have h := sum_le_sum (s:=(univ:Finset (I → Bool))) fun σ _ =>
    sum_le_sum (s:=(univ:Finset (Fin m → I))) fun js _ =>
      mul_le_mul_of_nonneg_left (actual_estimate kp law fac loc ne sys σ (t σ) (le σ)
        (labelsOf I js) (by simp [labelsOf] : (labelsOf I js).length = m)) (pow_nonneg zn I.card)
  refine h.trans ?_
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have cost : 0 ≤ charge m T κ (2/κ) := by
    have := cost_nn (by positivity : 0 ≤ 2/κ) m (massCost T κ)
    unfold charge;positivity
  have jn := joint_nn (table_nn F q) I
  have u : (I.card:ℝ)^m ≤ (m.factorial:ℝ)*(exp 1)^I.card := by
    rw [←exp_nat_mul,mul_one,mul_comm,←div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))]
    exact pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
  have v := shiftBase_one (zero_le_one.trans loc.Ap) kp (R^2/κ) s
  have vn := zero_le_one.trans v
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (by positivity))
    (by positivity)) ?_
  simp only [blockPrice,cover,expBase,mul_pow,←pow_mul]
  ring_nf
  <;> simp [Nat.mul_comm]

/-- Full sum over signs, selected blocks and all ordered mixed partials
supported in each block. The factor of the Gaussian intersection survives
the covariance and threshold perturbations. -/
theorem full_price (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (zn : 0 ≤ Z)
    (S : Finset (Finset (Fin p))) (ne : ∀ I : S,I.val.Nonempty)
    (Q : S → Mat p) (sys : ∀ I : S, System F (Q I) I.val (Dsize n p) R κ)
    (t : ∀ I : S, (I.val → Bool) → Vec p)
    (le : ∀ I σ, ∀ j ∈ I.val,q-s/√(Dsize n p) ≤ t I σ j) (m : ℕ) :
    (∑ I : S, ∑ σ : I.val → Bool, ∑ js : Fin m → I.val,
      Z^I.val.card * |mixed (normalMass (sys I).G I.val σ (t I σ)) ((labelsOf I.val js).map basis) 0|) ≤
      blockPrice m T κ * price K T (expBase T κ R s Z) * √(Dsize n p)^m := by
  refine (sum_le_sum (s:=univ) fun I _ =>
    one_block kp law fac loc (ne I) zn (sys I) (t I) (le I) m).trans ?_
  let v := expBase T κ R s Z
  have vn : 0 ≤ v := exp_base_nn zn
  have u : (∑ I : S,cover (table F q) v I.val) ≤ price K T v := by
    rw [Finset.univ_eq_attach,Finset.sum_attach]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ =>
      cover_nn (table_nn _ _) vn i)).trans ?_
    rw [cover_sum]
    exact generating_bound ku law fac loc le_rfl vn
  rw [←mul_sum]
  have b := block_price_nn (m:=m) (T:=T) kp
  exact (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by unfold v;ring)

end Counts
end HD44.Six
