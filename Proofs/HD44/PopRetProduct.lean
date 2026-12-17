import HD44.PopRetTri
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}

def support (i : Triple m) := ({i.1,i.2.1,i.2.2} : Finset (Fin m))

theorem edge_support (i : Triple m) :
    Uses (support i) (contact n F V I J a r₀ z t i) := by
  intro j hj X w
  simp only [support,mem_insert,mem_singleton,not_or] at hj
  simp only [contact,setAt,if_neg (Ne.symm hj.1),if_neg (Ne.symm hj.2.1),if_neg (Ne.symm hj.2.2)]

theorem edge_meas (i : Triple m) :
    Measurable (contact n F V I J a r₀ z t i) := by
  have bl (r b : ℝ) (j : Fin p) (k : Fin (F j).count) (l : Fin m) :
      Measurable (fun X : Rows m p => blend n F V I J r b (X l) j k) :=
    measurable_const.add (measurable_const.mul
      ((unit_meas n F I J j k).comp (measurable_pi_apply _)))
  have h (z : Vec p) (r v u q w c : ℝ) :
      Measurable (fun X : Rows m p => tri F z (blend n F V I J r v (X i.1))
        (blend n F V I J u q (X i.2.1)) (blend n F V I J w c (X i.2.2))) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      (Finset.measurable_sum _ fun k _ => measurable_const.mul
        (((bl _ _ _ _ _).mul (bl _ _ _ _ _)).mul (bl _ _ _ _ _)))
  have f : Measurable (fun X : Rows m p => rTri n F V I J a r₀ (X i.1) (X i.2.1) (X i.2.2)) :=
    h _ _ _ _ _ _ _
  have g : Measurable (fun X : Rows m p => zTri n F V I J a z (X i.1) (X i.2.1) (X i.2.2)) :=
    h _ _ _ _ _ _ _
  unfold contact
  dsimp only
  fun_prop

def price (n p : ℕ) (A B J a : ℝ) (d z : Vec p) (t : ℝ) :=
  ((∑ j,|d j|) + |t| * a^2*(∑ j,|z j|)) * (3*major A B J) / √(Dsize n p)

theorem price_eq_sum [NeZero m] :
    (∑ _i : Triple m, edgePrice n p m A B J a r₀ z t) = price n p A B J a r₀ z t := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  simp only [edgePrice,price,sum_const,card_univ,Triple,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  rw [show (m:ℝ)*((m:ℝ)*m) = (m:ℝ)^3 by ring, mul_comm ((m:ℝ)^3) (√(Dsize n p)), ←div_div, mul_div_cancel₀ _ (by positivity)]

def packed (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (I : Finset (Fin p)) (J a : ℝ) (s d z : Vec p) (t : ℝ) (X : Rows m p) :=
  integrand (fun _ x => wave (rowPhase n F V s z t x)) (contact n F V I J a d z t)
    univ (fun _ => 1) X

theorem pack_decay [NeZero m] (bp : 0 < b) (ru : ρ < 1)
    (success : Successful P n F I J θ B H b ρ)
    (Q : RowLaw p) (eq : (Q:Measure (Vec p)) = goodLaw P n F I J θ)
    (jp : 0 < J) (bn : 0 ≤ B) (an : 0 ≤ a) (au : a ≤ 1)
    (norm : ∀ j,(F j).Normalized n P A) (base : ∀ j i,|V j i| ≤ B)
    (ss : ∀ j, |s j| = 1) (hd : On r₀ I) (hz : On z I) (un : ∑ j,z j^2 = 1)
    (lo : 1 ≤ |t|) (hi : |t| * (√(Dsize n p))^9 ≤ H*(n:ℝ)^2) :
    ‖∫ X, packed n F V I J a s r₀ z t X ∂sample Q m‖ ≤
      exp (-(m*(lossRate b ρ 1/8 * min 1 (t^2/n))) +
        intCost * price n p A B J a r₀ z t) := by
  let f := fun (_ : Fin m) x => wave (rowPhase n F V s z t x)
  let c := lossRate b ρ 1/8 * min 1 (t^2/n)
  have fm (i) : Measurable (f i) := by
    have e : Measurable (rowPhase n F V s z t) := by
      rw [exact_phase]
      exact measurable_const.mul ((poly_meas _).comp clip_meas)
    unfold f wave
    fun_prop
  have fu : ∀ i x, ‖f i x‖ ≤ 1 := fun _ x => (wave_norm _).le
  have cp := loss_pos 1 bp ru
  have cu : c ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans (loss_upper bp)
  have e := success.2.2.2.2 V base s z ss hz un t lo hi
  have decay (i) : ‖∫ x,f i x ∂(Q:Measure (Vec p))‖ ≤ exp (-c) := by rw [eq];exact e
  have an' : 0 ≤ A := zero_le_one.trans (norm (0 : Fin p)).one
  have nn : 0 ≤ edgePrice n p m A B J a r₀ z t := by unfold edgePrice major;positivity
  have sd (i : Triple m) : (support i).card ≤ 3 := by
    unfold support
    exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))
  have h := interactions (fun _ : Fin m => Q) fm fu (fun _ => cu) decay
    (fun i => edge_meas i) (edge_bound jp bn an au norm base hd hz t) (fun _ => nn)
    support (fun i => edge_support i) sd zero_le_one (measurable_const (a:=(1:ℂ)))
    (fun _ => norm_one.le) (show Uses (∅ : Finset (Fin m))
      (fun _ : Rows m p => (1:ℂ)) from fun _ _ _ _ => rfl) univ
  rw [price_eq_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      card_empty,Nat.cast_zero,zero_sub,one_mul] at h
  exact h

end Osc.Retain
end HD44.Six
