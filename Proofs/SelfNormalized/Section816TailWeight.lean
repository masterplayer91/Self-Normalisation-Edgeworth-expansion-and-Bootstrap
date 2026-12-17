import SelfNormalized.Section816TailLinear
import SelfNormalized.Section814WeightCorr
import SelfNormalized.Section816InnerSample
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Tail
variable {n p:ℕ}
set_option maxHeartbeats 2000000

def bad (B H : ℝ) (x : Rows n p) : Set (Vec n) :=
  (weightBox n B)ᶜ ∪ ⋃ j : Fin p,
     ({w|n/8 < |quadQ (trim x j H) w|} ∪ {w|n/8 < |linW (trim x j H) w|})

theorem outside {x : Rows n p} {B H : ℝ} {w : Vec n} (ok : w ∉ bad B H x) (j : Fin p) :
    (∀i,|w i|≤B) ∧ |quadQ (trim x j H) w|≤n/8 ∧ |linW (trim x j H) w|≤n/8 := by
  have lo : w ∈ weightBox n B := by by_contra no;exact ok (Or.inl no)
  exact ⟨lo,le_of_not_gt (fun h=>ok (Or.inr (mem_iUnion.mpr ⟨j,Or.inl h⟩))),
    le_of_not_gt (fun h=>ok (Or.inr (mem_iUnion.mpr ⟨j,Or.inr h⟩)))⟩

theorem weight_price {H B : ℝ} (ho:1≤H) (bn:0≤B) :
    ∃ c : ℝ, 0<c ∧ ∀{n p:ℕ} [NeZero n] (ν:ProbabilityMeasure ℝ),weightClass ν B →
    ∀x:Rows n p, (sample ν n).real (bad B H x) ≤ p * (4*exp (-(c*n))) := by
  have hp := zero_lt_one.trans_le ho
  let D := 2*(1+H)
  have dp : 0 < D := by unfold D; positivity
  have d1 : 1 ≤ D := by unfold D; linarith
  obtain ⟨l,lp,ltail⟩ := lin_uniform dp.le bn
  let q := 1/(256*(B^2+1)^2 * (D^2)^2)
  have qp : 0<q := by unfold q; positivity
  let c := min q l
  refine ⟨c,lt_min qp lp,?_⟩
  intro n p _ ν hw x
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have cap(j:Fin p)(i) : |trim x j H i|≤D := trim_cap hp.le x j i
  let E := fun j : Fin p => {w|n/8 < |quadQ (trim x j H) w|} ∪ {w|n/8 < |linW (trim x j H) w|}
  have on(j:Fin p) : (sample ν n).real (E j) ≤ 4*exp (-(c*n)) := by
    let a := trim x j H
    have aa(i) : a i ^2 ≤ D^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cap j i) 2
    have ab : (∑i,a i ^2) ≤ n * D^2 := by simpa using sum_le_sum (s:=univ) fun i _=>aa i
    have lim : (n:ℝ)/8 ≤ 2*(B^2+1)*(n*D^2) := by
      have m : (n:ℝ) ≤ (n:ℝ)*D^2 := le_mul_of_one_le_right np.le (one_le_pow₀ d1)
      nlinarith only [m,np,mul_nonneg (sq_nonneg B) (show 0 ≤ (n:ℝ)*D^2 by positivity)]
    have t := quad_tail_gen ν hw bn a (sq_pos_of_pos dp) (mul_pos np (sq_pos_of_pos dp)) aa ab
      (by positivity) lim
    have eq : ((n:ℝ)/8)^2 / (4*((B^2+1)^2*(D^2*(n*D^2)))) = q*n := by
      unfold q; field_simp; ring
    rw [eq] at t
    have f := ltail ν hw a (cap j)
    have bq : exp (-(q*n)) ≤ exp (-(c*n)) := exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left ..) np.le))
    have bl : exp (-(l*n)) ≤ exp (-(c*n)) := exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right ..) np.le))
    apply (measureReal_union_le ..).trans ((add_le_add t f).trans _)
    linarith only [bq,bl]
  have bz : (sample ν n).real (weightBox n B)ᶜ = 0 := by
    have t := weightBox_cost hw (n:=n) Set.univ
    simpa only [univ_inter,compl_univ,measureReal_empty] using t
  unfold bad
  apply (measureReal_union_le ..).trans
  rw [bz,zero_add]
  apply (measureReal_iUnion_fintype_le E).trans
  simpa using sum_le_sum (s:=univ) fun j _=>on j
end OrdinaryWildThreeHalves.Section811.Tail
