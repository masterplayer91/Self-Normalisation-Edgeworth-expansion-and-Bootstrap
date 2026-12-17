import SelfNormalized.Section819CubicSigned
import SelfNormalized.Section818LargeSlack

/-! A polynomial price for the cubic tilt, including coincident indices. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811

theorem fit_hermite_l3 (m : Fin p → ℕ) (md : (∑ i,m i) ≤ 3) :
    FitL2 (fitHerm m) (fitH^3) := by
  refine ⟨fit_hermite_mem m,?_⟩
  let ms : ∀ _ : Fin p, MeasureSpace ℝ := fun _ => ⟨gaussianReal 0 1⟩
  let sf : ∀ i, @SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume :=
    fun _ => inferInstanceAs (SigmaFinite (gaussianReal 0 1))
  let f := fun (i : Fin p) (x : ℝ) => he (m i) x ^ 2
  simp only [fitHerm,←Finset.prod_pow]
  refine le_trans (@integral_fintype_prod_eq_prod ℝ _ (Fin p) _ (fun _ => ℝ) f ms sf).le ?_
  change (∏ i,∫ y,he (m i) y^2 ∂(gaussianReal 0 1)) ≤ _
  refine (prod_le_prod (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i _ => fit_he_sq (m i))).trans ?_
  rw [prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ fitH_lower md


theorem fit_cubic_l2 (u v r : Vec p) :
    FitL2 (fitCubic u v r) ((p:ℝ)^3*energy u*energy v*energy r*fitH^3) := by
  have h (i j l : Fin p) := (fit_hermite_l3 (fitIndex i+fitIndex j+fitIndex l)
    (by simp [fitIndex,sum_add_distrib])).smul (u i*v j*r l)
  apply (FitL2.sum (fun i => FitL2.sum (fun j => FitL2.sum (h i j)))).mono
  simp only [mul_pow,←sum_mul,←mul_sum,energy]
  ring_nf; exact le_rfl

theorem direction_energy {D : Fin k → Vec p} (du : ∀ j,energy (D j) ≤ 1/κ)
    (kp : 0 < κ) (u : Vec k) {r Q : ℝ} (hu : ∀ j, |u j| ≤ r)
    (rn : 0 ≤ r) (bound : k*r ≤ Q) :
    energy (fitDirection D u) ≤ Q^2*(1/κ) := by
  unfold energy fitDirection
  refine (sum_le_sum (fun i _ => sum_sq (fun j => u j*D j i))).trans ?_
  simp only [mul_pow,←mul_sum]
  rw [sum_comm]
  have h (j) : u j ^ 2 * (∑ i, D j i ^ 2) ≤ r^2*(1/κ) :=
    mul_le_mul (sq_le_sq.mpr ((hu j).trans (le_abs_self _))) (du j)
      (e_non (D j)) (sq_nonneg r)
  simp only [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun j _ => h j)
    (Nat.cast_nonneg k)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = ((k:ℝ)*r)^2*(1/κ) := by ring
    _ ≤ _ := by gcongr

def cubicPrice (κ : ℝ) := 2*((1/κ)^3*fitH^3 + (1/κ)^2*fitH^2)

theorem row_skew_l2 {D : Fin k → Vec p}
    (kp : 0 < κ) (t : ℝ) (u : Vec k) {Q : ℝ} (q1 : 1 ≤ Q) (pq : p ≤ Q)
    (ha : energy (fitDirection D u) ≤ Q^2*(1/κ))
    (hb : energy (fitDirection D (squareDir t u)) ≤ Q^2*(1/κ)) :
    FitL2 (rowSkew D t u) (Q^9*cubicPrice κ) := by
  let a := fitDirection D u
  let b := fitDirection D (squareDir t u)
  have an := e_non a
  have bn := e_non b
  have hn := zero_le_one.trans fitH_lower
  have qn := zero_le_one.trans q1
  apply ((((fit_cubic_l2 a a a).smul (1/6)).add ((fit_quadratic_l2 a b).smul (-1)))).mono
  have u₁ : (1/6:ℝ)^2*((p:ℝ)^3*energy a*energy a*energy a*fitH^3) ≤
      Q^9*((1/κ)^3*fitH^3) := by
    calc
      _ ≤ 1*(Q^3*(Q^2*(1/κ))*(Q^2*(1/κ))*(Q^2*(1/κ))*fitH^3) := by
        gcongr; norm_num
      _ = _ := by ring
  have u₂ : (-1:ℝ)^2*((p:ℝ)^2*energy a*energy b*fitH^2) ≤
      Q^9*((1/κ)^2*fitH^2) := by
    calc
      _ ≤ (-1:ℝ)^2*(Q^2*(Q^2*(1/κ))*(Q^2*(1/κ))*fitH^2) := by
        gcongr
      _ = Q^6*((1/κ)^2*fitH^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 (by decide)) (by positivity)
  unfold cubicPrice
  linarith only [u₁,u₂]

def cubicBase (κ : ℝ) := 1 + √(2*(fitNormBase κ^2 + cubicPrice κ))

theorem cubicBase_one (κ : ℝ) : 1 ≤ cubicBase κ :=
  le_add_of_nonneg_right (sqrt_nonneg _)

theorem large_norm [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (A:Fin k→Vec p) (J:Fin k↪Fin p)
    (fac:∀j l,(∑i,A j i*A l i)=pop J P j l) (x:Rows n p) {b t:ℝ} (bp:0<b) (bu:b≤1)
    (keep:∀j,x∉omittedColumn b (J j)) (tn:|t|≤n):
    fitSignedNorm P A J x t ≤ cubicBase κ * ((2*n*p:ℕ):ℝ)^6 :=by
  let Q:ℝ:=((2*n*p:ℕ):ℝ)
  let D:=fitDual P J A
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have pQ:(p:ℝ)≤Q:=by
    unfold Q; push_cast; exact le_mul_of_one_le_left (by positivity) (by linarith only [np])
  have nQ:(n:ℝ)≤Q:=by
    unfold Q; push_cast
    exact (show (n:ℝ)≤2*n by linarith).trans (le_mul_of_one_le_right (by positivity) pp)
  have q1 := np.trans nQ
  have qn := zero_le_one.trans q1
  have hk : (k:ℝ) ≤ p := by exact_mod_cast (show k≤p by simpa using Fintype.card_le_of_injective _ J.injective)
  have small : (k:ℝ)*(2*n) ≤ Q := by
    unfold Q;push_cast;rw [mul_comm (2*(n:ℝ))];gcongr
  have du:∀j,energy (D j) ≤ 1/κ:=fit_dual_energy data kp up A J fac
  have hn := zero_le_one.trans fitH_lower
  have cn : 0 ≤ cubicPrice κ := by unfold cubicPrice;positivity
  have row (i:Fin n) : FitL2 (rowSkew D t (centeredDesign J x i)) (Q^9*cubicPrice κ) := by
    let y := centeredDesign J x i
    have bound (j) : |y j| ≤ 2 := by
      refine (retained_centered_entry J x keep i j).trans ?_
      exact (div_le_self (by positivity) (Real.one_le_sqrt.mpr (logSize_ge_one n p))).trans
        (by linarith)
    apply row_skew_l2 kp t y q1 pQ
    · exact direction_energy du kp y (fun j => (bound j).trans (by linarith only [np]))
        (by positivity) small
    · refine direction_energy du kp (squareDir t y) ?_ (by positivity) small
      intro j
      rw [squareDir,abs_mul,abs_div,abs_pow]
      have h := pow_le_pow_left₀ (abs_nonneg _) (bound j) 2
      rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ (n:ℝ)/2*2^2 := mul_le_mul (div_le_div_of_nonneg_right tn (by norm_num)) h (by positivity) (by positivity)
        _ = _ := by ring
  have quad : FitL2 (EvenFit.fitSigned D (raw J x-pop J P) t) ((fitNormBase κ*Q^3)^2) := by
    refine ⟨EvenFit.fit_signed_mem ..,?_⟩
    exact (Real.sqrt_le_iff.mp (EvenFit.large_norm data kp up A J fac x bp bu keep tn)).2
  refine (sqrt_le_sqrt (quad.add (FitL2.sum row)).bound).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change √(2*((fitNormBase κ*Q^3)^2+n*(n*(Q^9*cubicPrice κ)))) ≤ cubicBase κ * Q^6
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (show (0:ℝ)≤1 by norm_num) :
      √(2*(fitNormBase κ^2+cubicPrice κ)) ≤ cubicBase κ) (by positivity))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow (√(2*(fitNormBase κ^2+cubicPrice κ))),sq_sqrt (by positivity)]
  calc
    _ ≤ 2*((fitNormBase κ*Q^3)^2+Q*(Q*(Q^9*cubicPrice κ))) := by gcongr
    _ = 2*(fitNormBase κ^2*Q^6+Q^11*cubicPrice κ) := by ring
    _ ≤ 2*(fitNormBase κ^2*Q^12+Q^12*cubicPrice κ) := by
      gcongr <;> first | exact q1 | norm_num
    _ = _ := by ring

end OrdinaryWildThreeHalves.EvenFit.One
end
