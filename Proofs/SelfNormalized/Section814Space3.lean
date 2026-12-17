/-
  Three-dimensional fitted self-normalized tail (sixth-moment route, GAP 3).
  Debraj's two-dimensional argument (`fitted_plane_tail`: Gram lower bound, tilt location,
  window integral, trace-marked tilt moments, finite mixture) carried out in three dimensions
  for `affineEnergy2`, the statistic of the two-centre deletion bound.
-/
import SelfNormalized.Section814DoubleDel

section
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves

/-- Linear form of a row. -/
def lin3 (z y : Vec 3) : ℝ := ∑ a, z a * y a
/-- Gram quadratic form of the sample. -/
def gram3 {n : ℕ} (x : Rows n 3) (z : Vec 3) : ℝ := ∑ i, (lin3 z (x i)) ^ 2
/-- Gram lower bound in every direction. -/
def spaceLower {n : ℕ} (k : ℝ) (x : Rows n 3) : Prop := ∀ z : Vec 3, k * energy z ≤ gram3 x z
/-- The three-direction fitted energy. -/
def fitted3 {n : ℕ} (x : Rows n 3) : ℝ :=
  affineEnergy2 (fun i => x i 0) (fun i => x i 1) (fun i => x i 2)
/-- Column sums. -/
def colSum3 {n : ℕ} (x : Rows n 3) (a : Fin 3) : ℝ := ∑ i, x i a
/-- Trace of the Gram matrix. -/
def trace3 {n : ℕ} (x : Rows n 3) : ℝ := ∑ i, energy (x i)

theorem spaceLower_meas {n : ℕ} (k : ℝ) : MeasurableSet {x : Rows n 3 | spaceLower k x} := by
  have : {x : Rows n 3 | spaceLower k x} = ⋂ z : Vec 3, {x | k * energy z ≤ gram3 x z} := by
    ext x; simp [spaceLower]
  rw [this]
  exact (isClosed_iInter fun z => isClosed_le continuous_const
    (by unfold gram3 lin3; fun_prop)).measurableSet

theorem gram3_le {n : ℕ} (x : Rows n 3) (z : Vec 3) : gram3 x z ≤ energy z * trace3 x := by
  unfold gram3 trace3; rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold lin3 energy
  exact sum_mul_sq_le_sq_mul_sq univ z (x i)

theorem sum_lin3 {n : ℕ} (x : Rows n 3) (z : Vec 3) :
    ∑ i, lin3 z (x i) = ∑ a, z a * colSum3 x a := by
  unfold lin3 colSum3; rw [sum_comm]; simp_rw [mul_sum]

theorem lin3_expand (z y : Vec 3) : lin3 z y = z 0 * y 0 + z 1 * y 1 + z 2 * y 2 := by
  simp [lin3, Fin.sum_univ_three]

theorem energy3 (z : Vec 3) : energy z = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  simp [energy, Fin.sum_univ_three]

private theorem pne3 {a d c sx sy k:ℝ} (kp:0<k) (low:planeLower k a d c) :
    let e:=planeForm a d c 1 (-(c/d))
    let z:=sx-(c/d)*sy
    let H:=z^2/e+sy^2/d
    let u:=z/e
    let v:=sy/d-(c/d)*u
    0<d ∧ 0<e ∧ u*sx+v*sy=H ∧ planeForm a d c u v=H :=by
  intro e z H u v
  have dp:0<d:=kp.trans_le (by simpa [planeForm] using low 0 1)
  have ep:0<e:=lt_of_lt_of_le (mul_pos kp (by positivity : 0<(1:ℝ)^2+(-(c/d))^2)) (low 1 (-(c/d)))
  have coef:a=e+c^2/d:=by dsimp only [e,planeForm];field_simp;ring
  have sq:planeForm a d c u v=e*u^2+d*(v+c/d*u)^2:=by
    unfold planeForm
    conv_lhs=>rw [coef]
    field_simp;ring
  have vId:v+c/d*u=sy/d:=by dsimp only [v];ring
  refine ⟨dp,ep,?_,?_⟩
  · dsimp only [v,u,H,z];field_simp [dp.ne',ep.ne'];ring
  · rw [sq,vId];dsimp only [u,H];field_simp [dp.ne',ep.ne'];ring

/-- An exact optimizer: a direction with linear value and quadratic value both equal to the
fitted energy. -/
theorem fitted3_optimizer {n : ℕ} (x : Rows n 3) {k : ℝ} (kp : 0 < k) (low : spaceLower k x) :
    ∃ z : Vec 3, ∑ a, z a * colSum3 x a = fitted3 x ∧ gram3 x z = fitted3 x := by
  set A : Fin n → ℝ := fun i => x i 0
  set B₁ : Fin n → ℝ := fun i => x i 1
  set B₂ : Fin n → ℝ := fun i => x i 2
  set q := ∑ i, B₂ i ^ 2 with hq
  have qp : 0 < q := by
    have := low ![0, 0, 1]
    simp only [gram3, lin3_expand, energy3] at this
    simp at this
    exact kp.trans_le (by simpa [B₂, hq] using this)
  set α := (∑ i, A i * B₂ i) / q
  set β := (∑ i, B₁ i * B₂ i) / q
  set A' := perpB B₂ A with hA'
  set B' := perpB B₂ B₁ with hB'
  have eA : ∀ i, A' i = A i - α * B₂ i := fun i => rfl
  have eB : ∀ i, B' i = B₁ i - β * B₂ i := fun i => rfl
  have oA : ∑ i, A' i * B₂ i = 0 := by
    simp_rw [eA, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, ← sq]
    simp only [α]; field_simp; rw [← hq]; ring
  have oB : ∑ i, B' i * B₂ i = 0 := by
    simp_rw [eB, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, ← sq]
    simp only [β]; field_simp; rw [← hq]; ring
  have row : ∀ (u v w : ℝ) i, lin3 ![u, v, w - u * α - v * β] (x i) = u * A' i + v * B' i + w * B₂ i := by
    intro u v w i; rw [lin3_expand, eA, eB]; simp [A, B₁, B₂]; ring
  have low2 : planeLower k (∑ i, A' i ^ 2) (∑ i, B' i ^ 2) (∑ i, A' i * B' i) := by
    intro u v
    rw [← plane_sum_form]
    have h := low ![u, v, 0 - u * α - v * β]
    simp only [gram3, row, zero_mul, add_zero, energy3] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    nlinarith [mul_nonneg kp.le (sq_nonneg (0 - u * α - v * β))]
  obtain ⟨dp, ep, lin, quad⟩ := pne3 (sx := ∑ i, A' i) (sy := ∑ i, B' i) kp low2
  set a := ∑ i, A' i ^ 2
  set d := ∑ i, B' i ^ 2
  set c := ∑ i, A' i * B' i
  set e := planeForm a d c 1 (-(c / d))
  set zz := (∑ i, A' i) - c / d * ∑ i, B' i
  set H := zz ^ 2 / e + (∑ i, B' i) ^ 2 / d
  set u := zz / e
  set v := (∑ i, B' i) / d - c / d * u
  have ss:(∑i,(A' i-c/d*B' i))=zz:=by simp only [zz];rw [sum_sub_distrib,mul_sum]
  have qq:(∑i,(A' i-c/d*B' i)^2)=e:=by
    simpa only [one_mul,neg_mul,←sub_eq_add_neg] using plane_sum_form A' B' 1 (-(c/d))
  have idH : affineEnergy A' B' = H := by
    change ((∑i,(A' i-c/d*B' i))/sqrt (∑i,(A' i-c/d*B' i)^2))^2+((∑ i, B' i)/sqrt d)^2=_
    rw [ss,qq,div_pow,div_pow,sq_sqrt ep.le,sq_sqrt dp.le]
  set w := (∑ i, B₂ i) / q
  have hE : fitted3 x = H + (∑ i, B₂ i) ^ 2 / q := by
    unfold fitted3 affineEnergy2
    change affineEnergy A' B' + ((∑ i, B₂ i) / sqrt q) ^ 2 = _
    rw [idH, div_pow, sq_sqrt qp.le]
  refine ⟨![u, v, w - u * α - v * β], ?_, ?_⟩
  · rw [← sum_lin3]; simp_rw [row]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, lin, hE]
    simp only [w]; field_simp; ring
  · unfold gram3; simp_rw [row]
    have pf := plane_sum_form A' B' u v
    rw [quad] at pf
    have ex : ∀ i, (u * A' i + v * B' i + w * B₂ i) ^ 2 =
        (u * A' i + v * B' i) ^ 2 + 2 * w * (u * (A' i * B₂ i) + v * (B' i * B₂ i)) + w ^ 2 * B₂ i ^ 2 := by
      intro i; ring
    simp_rw [ex]
    rw [sum_add_distrib, sum_add_distrib, pf, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum,
      ← mul_sum, oA, oB, hE]
    simp only [w]; field_simp; ring

/-- **Tilt location** in three dimensions. -/
theorem tilt3_location {n : ℕ} (x : Rows n 3) {t k : ℝ} (tp : 0 < t) (kp : 0 < k)
    (low : spaceLower k x) (high : t ^ 2 ≤ fitted3 x) :
    ∃ z : Vec 3, (∀ a, |z a| ≤ t / sqrt k) ∧
      t ^ 2 / 2 ≤ ∑ a, z a * colSum3 x a - gram3 x z / 2 := by
  obtain ⟨z₀, hl, hq⟩ := fitted3_optimizer x kp low
  set E := fitted3 x
  have Ep : 0 < E := (sq_pos_of_pos tp).trans_le high
  set f := t / sqrt E
  have fn : 0 ≤ f := div_nonneg tp.le (sqrt_nonneg _)
  have fsq : f ^ 2 * E = t ^ 2 := by simp only [f]; rw [div_pow, sq_sqrt Ep.le, div_mul_cancel₀ _ Ep.ne']
  have gsc : gram3 x (f • z₀) = f ^ 2 * gram3 x z₀ := by
    unfold gram3; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    unfold lin3; simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (∑ a, f * z₀ a * x i a) = f * ∑ a, z₀ a * x i a by rw [mul_sum]; ring_nf]; ring
  have q : gram3 x (f • z₀) = t ^ 2 := by rw [gsc, hq, fsq]
  have sk := sqrt_pos.mpr kp
  refine ⟨f • z₀, fun a => ?_, ?_⟩
  · have h := (low (f • z₀)).trans_eq q
    have ea : (f • z₀) a ^ 2 ≤ energy (f • z₀) :=
      single_le_sum (f := fun b => (f • z₀) b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
    apply (le_div_iff₀ sk).mpr
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) sk.le) tp.le).mp
    rw [mul_pow, sq_abs, sq_sqrt kp.le]
    nlinarith [mul_le_mul_of_nonneg_left ea kp.le]
  · have lin : ∑ a, (f • z₀) a * colSum3 x a = f * E := by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [← hl, mul_sum]; ring_nf
    rw [lin, q]
    have sqroot : t ≤ sqrt E := le_sqrt_of_sq_le high
    have g : f * E = t * sqrt E := by simp only [f]; field_simp; rw [mul_assoc, Real.mul_self_sqrt Ep.le]
    have : t ^ 2 ≤ f * E := by rw [g, pow_two]; exact mul_le_mul_of_nonneg_left sqroot tp.le
    linarith

/-- Uniform tilt measure on the cube `[-L, L]³`. -/
def rho3 (L : ℝ) : Measure (Vec 3) :=
  Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Icc (-L) L))

instance rho3_finite (L : ℝ) : IsFiniteMeasure (rho3 L) := by
  unfold rho3; infer_instance

theorem rho3_univ {L : ℝ} (hL : 0 ≤ L) : (rho3 L).real univ = (2 * L) ^ 3 := by
  unfold rho3
  rw [← Set.pi_univ, measureReal_def, Measure.pi_pi]
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by linarith)]; ring

theorem rho3_integrable {L : ℝ} (G : Vec 3 → ℝ) (hG : Continuous G) : Integrable G (rho3 L) := by
  unfold rho3; rw [← Measure.restrict_pi_pi]
  exact hG.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem side3 {z g h L : ℝ} (hn : 0 ≤ h) (room : |z| + h ≤ L) :
    ∃ lo : ℝ, Icc lo (lo + h) ⊆ Icc (-L) L ∧ ∀ y ∈ Icc lo (lo + h), |y - z| ≤ h ∧ 0 ≤ (y - z) * g := by
  have b := abs_le.mp (show |z| ≤ L - h by linarith only [room])
  by_cases hg : 0 ≤ g
  · refine ⟨z, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩, fun y hy => ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · exact mul_nonneg (by linarith [hy.1]) hg
  · push_neg at hg
    refine ⟨z - h, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩, fun y hy => ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hy.2]) hg.le

theorem gram3_shift {n : ℕ} (x : Rows n 3) (z Δ : Vec 3) :
    gram3 x (z + Δ) = gram3 x z + 2 * ∑ a, Δ a * ∑ i, x i a * lin3 z (x i) + gram3 x Δ := by
  unfold gram3
  have e : ∀ i, lin3 (z + Δ) (x i) = lin3 z (x i) + lin3 Δ (x i) := by
    intro i; unfold lin3; rw [← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply]; ring
  simp_rw [e, add_sq, sum_add_distrib]
  congr 1; congr 1
  rw [mul_sum]
  have : ∀ i, 2 * lin3 z (x i) * lin3 Δ (x i) = 2 * ∑ a, Δ a * (x i a * lin3 z (x i)) := by
    intro i; rw [show lin3 Δ (x i) = ∑ a, Δ a * x i a from rfl, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_; ring
  simp_rw [this, ← mul_sum]; rw [sum_comm]; simp_rw [mul_sum]

/-- **Window integral** in three dimensions: a cube of side `1/√(3T/2)` absorbs the Gram form. -/
theorem window3 {n : ℕ} (x : Rows n 3) {t L : ℝ} (z₀ : Vec 3) (hT : 0 < trace3 x)
    (room : ∀ a, |z₀ a| + 1 / sqrt (3 * trace3 x / 2) ≤ L)
    (height : t ^ 2 / 2 ≤ ∑ a, z₀ a * colSum3 x a - gram3 x z₀ / 2) :
    exp (t ^ 2 / 2 - 1) ≤ ∫ z, sqrt (3 * trace3 x / 2) ^ 3 *
      exp (∑ a, z a * colSum3 x a - gram3 x z / 2) ∂(rho3 L) := by
  set T := trace3 x
  set r := sqrt (3 * T / 2)
  have rp : 0 < r := sqrt_pos.mpr (by positivity)
  set h := 1 / r
  have hp : 0 < h := by positivity
  have r2 : r ^ 2 = 3 * T / 2 := sq_sqrt (by positivity)
  have h2T : 3 * h ^ 2 * T = 2 := by
    simp only [h]; rw [div_pow, one_pow, r2]; field_simp; ring
  let g : Fin 3 → ℝ := fun a => colSum3 x a - ∑ i, x i a * lin3 z₀ (x i)
  have sd : ∀ a, ∃ lo : ℝ, Icc lo (lo + h) ⊆ Icc (-L) L ∧
      ∀ y ∈ Icc lo (lo + h), |y - z₀ a| ≤ h ∧ 0 ≤ (y - z₀ a) * g a :=
    fun a => side3 hp.le (room a)
  choose lo hsub hpt using sd
  set W : Set (Vec 3) := Set.univ.pi fun a => Icc (lo a) (lo a + h)
  set F : Vec 3 → ℝ := fun z => r ^ 3 * exp (∑ a, z a * colSum3 x a - gram3 x z / 2)
  have Fc : Continuous F := by simp only [F]; unfold gram3 lin3; fun_prop
  have Fn : ∀ z, 0 ≤ F z := fun z => mul_nonneg (by positivity) (exp_pos _).le
  have point : ∀ z ∈ W, r ^ 3 * exp (t ^ 2 / 2 - 1) ≤ F z := by
    intro z hz
    have hz' : ∀ a, z a ∈ Icc (lo a) (lo a + h) := fun a => hz a (mem_univ a)
    set Δ : Vec 3 := z - z₀
    have zz : z = z₀ + Δ := by simp [Δ]
    have dl : ∀ a, |Δ a| ≤ h ∧ 0 ≤ Δ a * g a := fun a => hpt a (z a) (hz' a)
    have en : energy Δ ≤ 3 * h ^ 2 := by
      rw [energy3]
      have := fun a => (sq_le_sq₀ (abs_nonneg (Δ a)) hp.le).mpr (dl a).1
      simp only [sq_abs] at this
      linarith [this 0, this 1, this 2]
    have gq : gram3 x Δ ≤ 2 := by
      have := gram3_le x Δ
      have tn : 0 ≤ T := hT.le
      nlinarith [mul_le_mul_of_nonneg_right en tn]
    have lg : 0 ≤ ∑ a, Δ a * g a := sum_nonneg fun a _ => (dl a).2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    rw [zz, gram3_shift]
    have lin : ∑ a, (z₀ + Δ) a * colSum3 x a = ∑ a, z₀ a * colSum3 x a + ∑ a, Δ a * colSum3 x a := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_; simp only [Pi.add_apply]; ring
    have gs : ∑ a, Δ a * g a = ∑ a, Δ a * colSum3 x a - ∑ a, Δ a * ∑ i, x i a * lin3 z₀ (x i) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun a _ => ?_; simp only [g]; ring
    rw [lin]; linarith
  have Wm : MeasurableSet W := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have FI := rho3_integrable (L := L) F Fc
  have vol : (rho3 L).real W = h ^ 3 := by
    unfold rho3; rw [measureReal_def, Measure.pi_pi]
    have e : ∀ a, ((volume : Measure ℝ).restrict (Icc (-L) L)) (Icc (lo a) (lo a + h)) =
        ENNReal.ofReal h := by
      intro a
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr (hsub a), Real.volume_Icc]
      ring_nf
    simp_rw [e]; rw [prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hp.le]
  have low := setIntegral_mono_on (integrableOn_const.mpr (Or.inr (measure_lt_top _ _)) :
    IntegrableOn (fun _ => r ^ 3 * exp (t ^ 2 / 2 - 1)) W (rho3 L)) FI.integrableOn Wm point
  rw [setIntegral_const, smul_eq_mul, vol] at low
  have top := setIntegral_le_integral (s := W) FI (ae_of_all _ Fn)
  have hr : h ^ 3 * (r ^ 3 * exp (t ^ 2 / 2 - 1)) = exp (t ^ 2 / 2 - 1) := by
    simp only [h]; field_simp
  rw [hr] at low
  exact low.trans top

theorem sum3_fourth (a b c : ℝ) : (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (b^2 - c^2), sq_nonneg (a^2 - c^2)]
  have h0 : 0 ≤ (a + b + c) ^ 2 := sq_nonneg _
  calc (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * (a ^ 4 + b ^ 4 + c ^ 4)) := by linarith
    _ = _ := by ring

theorem rpow_three_halves_le (y : ℝ) (hy : 0 ≤ y) : y ^ (3 / 2 : ℝ) ≤ 1 + y ^ 2 := by
  rcases le_or_lt y 1 with h | h
  · have := Real.rpow_le_one hy h (by norm_num : (0:ℝ) ≤ 3 / 2)
    nlinarith [sq_nonneg y]
  · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at this
    linarith

/-- The window prefactor is dominated by row sums. -/
theorem prefactor3_le {n : ℕ} (x : Rows n 3) :
    sqrt (3 * trace3 x / 2) ^ 3 ≤ sqrt n * ∑ i, (1 + (3 / 2 * energy (x i)) ^ 2) := by
  have en : ∀ i, 0 ≤ 3 / 2 * energy (x i) := fun i => by
    unfold energy; positivity
  have e : 3 * trace3 x / 2 = ∑ i, 3 / 2 * energy (x i) := by
    unfold trace3; rw [show 3 * (∑ i, energy (x i)) / 2 = (3/2) * ∑ i, energy (x i) by ring, mul_sum]
  have Y0 : 0 ≤ 3 * trace3 x / 2 := by rw [e]; exact sum_nonneg fun i _ => en i
  have r : sqrt (3 * trace3 x / 2) ^ 3 = (3 * trace3 x / 2) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Y0]; norm_num
  rw [r, e]
  have pm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (univ : Finset (Fin n)))
    (f := fun i => 3 / 2 * energy (x i)) (p := 3 / 2) (by norm_num) (fun i _ => en i)
  simp only [card_univ, Fintype.card_fin] at pm
  have sq : (n : ℝ) ^ (3 / 2 - 1 : ℝ) = sqrt n := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [sq] at pm
  refine pm.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => rpow_three_halves_le _ (en i))
    (sqrt_nonneg _))

/-- **Trace-marked tilt moment** in three dimensions. -/
theorem sample_tilt3 {n : ℕ} (P : ProbabilityMeasure (Vec 3)) {M κ K L : ℝ}
    (data : dataClass P M κ K) (lp : 0 < L) {z : Vec 3} (zb : ∀ a, |z a| ≤ L) :
    let Φ := fun x : Rows n 3 => sqrt (3 * trace3 x / 2) ^ 3
    let W := fun x : Rows n 3 => ∏ i, quadraticWeight (lin3 z (x i))
    Integrable (fun x => Φ x * W x) (sample P n) ∧
    (∫ x, Φ x * W x ∂sample P n) ≤
      sqrt n * ((1 + 21 * M) / 2) * ((n:ℝ) * (2 * exp 1 * exp ((n:ℝ) * (canonicalConstant * (1 + 81 * M) * L ^ 3)))) := by
  intro Φ W
  let m : Measure (Vec 3) := P
  have Mn : 0 ≤ M := (integral_nonneg (μ := m) (fun x => show 0 ≤ x (0:Fin 3) ^ 4 by positivity)).trans (data.1 0).2.2.2
  have i4 : ∀ a : Fin 3, Integrable (fun y : Vec 3 => y a ^ 4) m := fun a => (data.1 a).2.2.1
  have i1 : ∀ a : Fin 3, Integrable (fun y : Vec 3 => y a) m := by
    intro a
    apply ((integrable_const (1:ℝ)).add (i4 a)).mono' (measurable_pi_apply a).aestronglyMeasurable
    filter_upwards with y; change |y a| ≤ 1 + y a ^ 4
    have h := sq_nonneg (|y a| - 1); rw [show (|y a| - 1) ^ 2 = (|y a|) ^ 2 - 2 * |y a| + 1 by ring, sq_abs] at h
    nlinarith only [h, sq_nonneg (y a ^ 2 - 1)]
  -- the tilt factor
  let Z := fun y : Vec 3 => ∑ a, (z a / L) * y a
  have zm : Measurable Z := by dsimp only [Z]; fun_prop
  have c1 : ∀ a, |z a / L| ≤ 1 := fun a => by rw [abs_div, abs_of_pos lp, div_le_one lp]; exact zb a
  have small : ∀ (w y : ℝ), |w| ≤ 1 → (w * y) ^ 4 ≤ y ^ 4 := by
    intro w y h; rw [mul_pow]; apply mul_le_of_le_one_left (by positivity)
    have q := pow_le_pow_left₀ (abs_nonneg w) h 4
    simpa only [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ w ^ 4), one_pow] using q
  have bd : ∀ y : Vec 3, Z y ^ 4 ≤ 27 * (y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4) := by
    intro y; simp only [Z, Fin.sum_univ_three]
    refine (sum3_fourth _ _ _).trans ?_
    have := small _ (y 0) (c1 0); have := small _ (y 1) (c1 1); have := small _ (y 2) (c1 2)
    linarith
  have i01 : Integrable (fun y : Vec 3 => y 0 ^ 4 + y 1 ^ 4) m := (i4 0).add (i4 1)
  have i012 : Integrable (fun y : Vec 3 => y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4) m := i01.add (i4 2)
  have hI : ∫ y : Vec 3, (y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4) ∂m =
      (∫ y : Vec 3, y 0 ^ 4 ∂m) + (∫ y : Vec 3, y 1 ^ 4 ∂m) + ∫ y : Vec 3, y 2 ^ 4 ∂m := by
    rw [integral_add i01 (i4 2), integral_add (i4 0) (i4 1)]
  have gm : Integrable (fun y : Vec 3 => 27 * (y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4)) m := i012.const_mul _
  have zi : Integrable (fun y => Z y ^ 4) m := gm.mono' (zm.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Z y ^ 4)]; exact bd y)
  have zm4 : (∫ y, Z y ^ 4 ∂m) ≤ 81 * M := by
    have w := integral_mono zi gm bd
    rw [integral_const_mul, hI] at w
    linarith only [w, (data.1 0).2.2.2, (data.1 1).2.2.2, (data.1 2).2.2.2]
  have z0 : (∫ y, Z y ∂m) = 0 := by
    simp only [Z]; rw [integral_finset_sum _ (fun a _ => (i1 a).const_mul _)]
    refine sum_eq_zero fun a _ => ?_
    rw [integral_const_mul, (data.1 a).1, mul_zero]
  let f := fun y : Vec 3 => quadraticWeight (lin3 z y)
  have eq : ∀ y, lin3 z y = L * Z y := by
    intro y; simp only [lin3, Z, mul_sum]; refine sum_congr rfl fun a _ => ?_; field_simp
  have fcap : (∫ y, f y ∂m) ≤ exp (canonicalConstant * (1 + 81 * M) * L ^ 3) := by
    simp only [f]; simp_rw [eq]
    simpa only [abs_of_pos lp] using quadraticWeight_mean P Z zm zi z0 zm4 L
  -- the row mark
  let R := fun y : Vec 3 => 2 * (1 + (3 / 2 * energy y) ^ 2) / (1 + 21 * M)
  have CRp : 0 < 1 + 21 * M := by linarith
  have Rm : Measurable R := by dsimp only [R, energy]; fun_prop
  have Rn : ∀ y, 0 ≤ R y := fun y => by dsimp only [R]; positivity
  have ebd : ∀ y : Vec 3, (3 / 2 * energy y) ^ 2 ≤ 27 / 4 * (y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4) := by
    intro y; rw [energy3]
    nlinarith [sq_nonneg (y 0 ^ 2 - y 1 ^ 2), sq_nonneg (y 1 ^ 2 - y 2 ^ 2), sq_nonneg (y 0 ^ 2 - y 2 ^ 2)]
  have Rdom : ∀ y : Vec 3, R y ≤ 2 * (1 + 27 / 4 * (y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4)) / (1 + 21 * M) := by
    intro y; dsimp only [R]; gcongr; linarith [ebd y]
  have gi2 : Integrable (fun y : Vec 3 => 2 * (1 + 27 / 4 * (y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4)) / (1 + 21 * M)) m :=
    (((integrable_const 1).add (i012.const_mul (27 / 4))).const_mul 2).div_const _
  have Ri : Integrable R m := gi2.mono' Rm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (Rn y)]; exact Rdom y)
  have Ra : (∫ y, R y ∂m) ≤ 2 := by
    refine (integral_mono Ri gi2 Rdom).trans ?_
    have ic : Integrable (fun y : Vec 3 => 27 / 4 * (y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4)) m := i012.const_mul _
    rw [integral_div, integral_const_mul, integral_add (integrable_const 1) ic, integral_const_mul, hI]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
    rw [div_le_iff₀ CRp]
    nlinarith [(data.1 0).2.2.2, (data.1 1).2.2.2, (data.1 2).2.2.2]
  have mt := marked_trace_moment P n f R (by dsimp only [f, quadraticWeight, lin3]; fun_prop) Rm
    (fun _ => (exp_pos _).le) (fun _ => quadraticWeight_cap _) Rn Ri Ra
    (by unfold canonicalConstant; positivity) fcap
  simp only at mt
  have Wn : ∀ x : Rows n 3, 0 ≤ W x := fun x => prod_nonneg fun i _ => (exp_pos _).le
  have dom : ∀ x : Rows n 3, Φ x * W x ≤ (sqrt n * ((1 + 21 * M) / 2)) * ((∑ i, R (x i)) * W x) := by
    intro x
    have p := prefactor3_le x
    have e : ∑ i, (1 + (3 / 2 * energy (x i)) ^ 2) = (1 + 21 * M) / 2 * ∑ i, R (x i) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; dsimp only [R]; field_simp; ring
    rw [e] at p
    calc Φ x * W x ≤ (sqrt n * ((1 + 21 * M) / 2 * ∑ i, R (x i))) * W x :=
          mul_le_mul_of_nonneg_right p (Wn x)
      _ = _ := by ring
  have Φm : Measurable (fun x => Φ x * W x) := by
    dsimp only [Φ, W, trace3, energy, quadraticWeight, lin3]; fun_prop
  have I2 := mt.1.const_mul (sqrt n * ((1 + 21 * M) / 2))
  have Φn : ∀ x : Rows n 3, 0 ≤ Φ x * W x := fun x => mul_nonneg (by dsimp only [Φ]; positivity) (Wn x)
  have ii : Integrable (fun x => Φ x * W x) (sample P n) := I2.mono' Φm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (Φn x)]; exact dom x)
  refine ⟨ii, ?_⟩
  refine (integral_mono ii I2 dom).trans ?_
  rw [integral_const_mul]
  have c0 : 0 ≤ sqrt n * ((1 + 21 * M) / 2) := by positivity
  exact mul_le_mul_of_nonneg_left mt.2 c0

/-- **Small Gram eigenvalue** in three dimensions. -/
theorem space_small_gram {n : ℕ} [NeZero n] (P : ProbabilityMeasure (Vec 3)) {M : ℝ}
    (data : dataClass P M 1 1) :
    (sample P n).real {x | ¬ spaceLower ((n:ℝ) / 4) x} ≤
      18 * exp (-(n:ℝ) / (4096 * (planeCut M) ^ 2)) := by
  let U := planeCut M
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have Mn : 0 ≤ M := (integral_nonneg (μ := (P : Measure (Vec 3))) (fun x => show 0 ≤ x (0:Fin 3) ^ 4 by positivity)).trans (data.1 0).2.2.2
  have up : 0 < U := by dsimp [U, planeCut]; positivity
  let d : ℝ := 1 / 16
  have dp : 0 < d := by norm_num [d]
  have db : d ≤ 4 * U := by dsimp [d, U, planeCut]; linarith
  let J : Fin 3 ↪ Fin 3 := Function.Embedding.refl _
  have h := small_row_spectral_failure_of_lower (n := n) P (smallRowLower_of_data P data) up dp db J
  have cap : 9 * M / U ≤ 9 / 16 := by
    rw [div_le_iff₀ up]; dsimp [U, planeCut]; nlinarith
  have sub : {x : Rows n 3 | ¬ spaceLower ((n:ℝ) / 4) x} ⊆ {x | ∃ v : Vec 3,
      blockAverage univ (fun y => (oneProjection v (smallRow J U y)) ^ 2) x <
        (1 - ((3:ℕ):ℝ) ^ 2 * M / U - d * ((3:ℕ):ℝ)) * energy v} := by
    intro x hx
    simp only [spaceLower, not_forall, not_le, mem_setOf_eq] at hx
    obtain ⟨z, hz⟩ := hx
    have item : ∀ i, (oneProjection z (smallRow J U (x i))) ^ 2 ≤ (lin3 z (x i)) ^ 2 := by
      intro i; dsimp only [smallRow]; split_ifs
      · simp [oneProjection, lin3, J]
      · simpa only [oneProjection, Pi.zero_apply, mul_zero, sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
          using sq_nonneg (lin3 z (x i))
    refine ⟨z, ?_⟩
    have beta : blockAverage univ (fun y => (oneProjection z (smallRow J U y)) ^ 2) x < (1/4 : ℝ) * energy z := by
      apply (div_lt_iff₀ np).mpr
      apply (sum_le_sum (s := univ) (fun i _ => item i)).trans_lt
      change gram3 x z < _; linarith
    refine beta.trans_le ?_
    have en : 0 ≤ energy z := sum_nonneg fun _ _ => sq_nonneg _
    apply mul_le_mul_of_nonneg_right _ en
    push_cast; dsimp only [d]; linarith only [cap]
  apply (measureReal_mono sub).trans
  have hc : (-(n:ℝ) * d ^ 2 / (16 * U ^ 2)) = -(n:ℝ) / (4096 * U ^ 2) := by dsimp only [d]; ring_nf
  change (sample P n).real {x | ∃ v : Vec 3, blockAverage univ (fun y => (oneProjection v (smallRow J U y)) ^ 2) x <
      (1 - ((3:ℕ):ℝ) ^ 2 * M / U - d * ((3:ℕ):ℝ)) * energy v} ≤ ((3:ℕ):ℝ) ^ 2 * 2 * exp (-(n:ℝ) * d ^ 2 / (16 * U ^ 2)) at h
  rw [hc, show ((3:ℕ):ℝ) ^ 2 * 2 = 18 by norm_num] at h; exact h

theorem rho3_ae {L : ℝ} : ∀ᵐ z ∂(rho3 L), ∀ a, z a ∈ Icc (-L) L := by
  unfold rho3; rw [← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun (_ : Fin 3) => measurableSet_Icc)] with z hz
  exact fun a => hz a (mem_univ a)

/-- Explicit three-dimensional price. -/
def space3Price (M : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  18 * exp (-(n:ℝ) / (4096 * (planeCut M) ^ 2)) +
    (2 * ((t + 1) / sqrt ((n:ℝ) / 4))) ^ 3 *
      (sqrt n * ((1 + 21 * M) / 2) * ((n:ℝ) * (2 * exp 1 *
        exp ((n:ℝ) * (canonicalConstant * (1 + 81 * M) * ((t + 1) / sqrt ((n:ℝ) / 4)) ^ 3))))) /
      exp (t ^ 2 / 2 - 1)

/-- **Three-dimensional fitted self-normalized tail.** -/
theorem fitted3_tail {n : ℕ} [NeZero n] (P : ProbabilityMeasure (Vec 3)) {M t : ℝ}
    (data : dataClass P M 1 1) (tp : 0 < t) :
    (sample P n).real {x | t ^ 2 ≤ fitted3 x} ≤ space3Price M n t := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  set k : ℝ := n / 4
  have kp : 0 < k := by positivity
  have sk := sqrt_pos.mpr kp
  set L := (t + 1) / sqrt k
  have lp : 0 < L := div_pos (by linarith) sk
  let F := fun (x : Rows n 3) (z : Vec 3) => sqrt (3 * trace3 x / 2) ^ 3 * ∏ i, quadraticWeight (lin3 z (x i))
  let E := {x : Rows n 3 | spaceLower k x ∧ t ^ 2 ≤ fitted3 x}
  have fm : Measurable (Function.uncurry F) := by
    dsimp only [Function.uncurry, F, trace3, energy, quadraticWeight, lin3]; fun_prop
  have fn : ∀ x z, 0 ≤ F x z := fun x z => mul_nonneg (by positivity) (prod_nonneg fun i _ => (exp_pos _).le)
  have em : MeasurableSet E := (spaceLower_meas k).inter
    (measurableSet_le measurable_const (affineEnergy2_measurable (fun x : Rows n 3 => fun i => x i 0)
      (fun x => fun i => x i 1) (fun x => fun i => x i 2) (fun _ => by fun_prop) (fun _ => by fun_prop)
        (fun _ => by fun_prop)))
  have slice : ∀ᵐ z ∂(rho3 L), Integrable (fun x => F x z) (sample P n) ∧
      (∫ x, F x z ∂(sample P n)) ≤ sqrt n * ((1 + 21 * M) / 2) * ((n:ℝ) * (2 * exp 1 *
        exp ((n:ℝ) * (canonicalConstant * (1 + 81 * M) * L ^ 3)))) := by
    filter_upwards [rho3_ae] with z hz
    exact sample_tilt3 P data lp (fun a => abs_le.mpr (hz a))
  have low : ∀ x ∈ E, exp (t ^ 2 / 2 - 1) ≤ ∫ z, F x z ∂(rho3 L) := by
    intro x hx
    obtain ⟨z₀, zb, ht⟩ := tilt3_location x tp kp hx.1 hx.2
    have T0 : k ≤ trace3 x := by
      have g := hx.1 ![1, 0, 0]
      simp only [gram3, lin3_expand, energy3] at g
      simp at g
      unfold trace3
      refine g.trans (sum_le_sum fun i _ => ?_)
      rw [energy3]; nlinarith [sq_nonneg (x i 1), sq_nonneg (x i 2)]
    have Tp : 0 < trace3 x := kp.trans_le T0
    have hh : 1 / sqrt (3 * trace3 x / 2) ≤ 1 / sqrt k :=
      one_div_le_one_div_of_le sk (sqrt_le_sqrt (by linarith))
    have room : ∀ a, |z₀ a| + 1 / sqrt (3 * trace3 x / 2) ≤ L := by
      intro a; have := zb a; simp only [L]; rw [add_div]; linarith
    have w := window3 x z₀ Tp room ht
    refine w.trans_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [F]; congr 1
    unfold quadraticWeight; rw [← Real.exp_sum]; congr 1
    rw [sum_sub_distrib, sum_lin3, ← sum_div]; rfl
  have b := finite_mixture_bound (sample P n) (rho3 L) F fm fn (exp_pos _) slice E em low
  have sub : {x : Rows n 3 | t ^ 2 ≤ fitted3 x} ⊆ {x | ¬ spaceLower k x} ∪ E := by
    intro x hx; by_cases h : spaceLower k x
    · exact Or.inr ⟨h, hx⟩
    · exact Or.inl h
  refine ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans ?_
  unfold space3Price
  refine add_le_add (space_small_gram P data) (b.trans_eq ?_)
  rw [rho3_univ lp.le]

/-- The row of the bootstrap of a bootstrap sample, as a vector. -/
def tripleVec {p : ℕ} (j : Fin p) (z : (Vec p × ℝ) × ℝ) : Vec 3 := ![z.2 * (z.1.2 * z.1.1 j), z.2 * z.1.2, z.2]

theorem tripleVec_meas {p : ℕ} (j : Fin p) : Measurable (tripleVec j) := by
  apply measurable_pi_lambda; intro i; fin_cases i <;> dsimp [tripleVec] <;> fun_prop

def tripleVecLaw {p : ℕ} (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ) (j : Fin p) :
    ProbabilityMeasure (Vec 3) := (tripleLaw P ν).map (tripleVec_meas j).aemeasurable

/-- The triple row `(W'WX_j, W'W, W')` is isotropic with a uniform fourth moment. -/
theorem tripleVec_data {p : ℕ} (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ) (j : Fin p)
    {M κ K B : ℝ} (data : dataClass P M κ K) (weights : weightClass ν B) :
    dataClass (tripleVecLaw P ν j) ((1 + M) * (1 + B ^ 4) ^ 2) 1 1 := by
  let μ : Measure (Vec p) := P
  let ρ : Measure ℝ := ν
  let T := tripleLaw P ν
  let Q := tripleVecLaw P ν j
  let X := fun x : Vec p => x j
  have xm : Measurable X := measurable_pi_apply j
  have trans : ∀ (f : Vec 3 → ℝ), Measurable f →
      (∫ y, f y ∂(Q : Measure (Vec 3))) = ∫ z, f (tripleVec j z) ∂((μ.prod ρ).prod ρ) :=
    fun f fm => integral_map (tripleVec_meas j).aemeasurable fm.aestronglyMeasurable
  have mp : MeasurePreserving (tripleVec j) (T : Measure ((Vec p × ℝ) × ℝ)) (Q : Measure (Vec 3)) :=
    ⟨tripleVec_meas j, rfl⟩
  have iX4 : Integrable (fun x => X x ^ 4) μ := (data.1 j).2.2.1
  have iX : Integrable X μ := by
    apply ((integrable_const (1:ℝ)).add iX4).mono' xm.aestronglyMeasurable
    filter_upwards with x
    change |X x| ≤ 1 + X x ^ 4; have h := sq_nonneg (|X x| - 1); rw [show (|X x| - 1) ^ 2 = (|X x|) ^ 2 - 2 * |X x| + 1 by ring, sq_abs] at h
    nlinarith only [h, sq_nonneg (X x ^ 2 - 1)]
  have iX2 : Integrable (fun x => X x ^ 2) μ := by
    apply ((integrable_const (1:ℝ)).add iX4).mono' (xm.pow_const 2).aestronglyMeasurable
    filter_upwards with x; change |X x ^ 2| ≤ 1 + X x ^ 4; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [sq_nonneg (X x ^ 2 - 1)]
  have iW4 : Integrable (fun w : ℝ => w ^ 4) ρ := (integrable_const (B ^ 4)).mono' (measurable_id.pow_const 4).aestronglyMeasurable (weights.2.2.mono fun w hw => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw 4)
  have W4 : (∫ w, w ^ 4 ∂ρ) ≤ B ^ 4 := by
    have a := integral_mono_ae iW4 (integrable_const (B ^ 4)) (weights.2.2.mono fun w hw => by
      change w ^ 4 ≤ B ^ 4
      have z := pow_le_pow_left₀ (abs_nonneg _) hw 4; simpa only [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ w ^ 4)] using z)
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using a
  have iW : Integrable (fun w : ℝ => w) ρ := by
    apply ((integrable_const (1:ℝ)).add iW4).mono' measurable_id.aestronglyMeasurable
    filter_upwards with w
    change |w| ≤ 1 + w ^ 4; have h := sq_nonneg (|w| - 1); rw [show (|w| - 1) ^ 2 = (|w|) ^ 2 - 2 * |w| + 1 by ring, sq_abs] at h
    nlinarith only [h, sq_nonneg (w ^ 2 - 1)]
  have iW2 : Integrable (fun w : ℝ => w ^ 2) ρ := by
    apply ((integrable_const (1:ℝ)).add iW4).mono' (measurable_id.pow_const 2).aestronglyMeasurable
    filter_upwards with w; change |w ^ 2| ≤ 1 + w ^ 4; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [sq_nonneg (w ^ 2 - 1)]
  have X04 : (∫ x, X x ^ 4 ∂μ) ≤ M := (data.1 j).2.2.2
  have Mn : 0 ≤ M := (integral_nonneg (μ := μ) (fun x => show 0 ≤ X x ^ 4 by positivity)).trans X04
  have Bn : 0 ≤ B ^ 4 := by positivity
  have zX : (∫ x, X x ∂μ) = 0 := (data.1 j).1
  have z1 : (∫ x, X x ^ 2 ∂μ) = 1 := (data.1 j).2.1
  have zW : (∫ w, w ∂ρ) = 0 := weights.1
  have w1 : (∫ w, w ^ 2 ∂ρ) = 1 := weights.2.1
  have one : (∫ _x : Vec p, (1:ℝ) ∂μ) = 1 := by simp
  have oneρ : (∫ _w : ℝ, (1:ℝ) ∂ρ) = 1 := by simp
  -- integrals of separable functions
  have sep : ∀ (f : Vec p → ℝ) (g h : ℝ → ℝ),
      (∫ z : (Vec p × ℝ) × ℝ, h z.2 * (g z.1.2 * f z.1.1) ∂((μ.prod ρ).prod ρ)) =
        (∫ w, h w ∂ρ) * ((∫ w, g w ∂ρ) * ∫ x, f x ∂μ) := by
    intro f g h
    have e1 : (∫ z : (Vec p × ℝ) × ℝ, h z.2 * (g z.1.2 * f z.1.1) ∂((μ.prod ρ).prod ρ)) =
        (∫ y : Vec p × ℝ, g y.2 * f y.1 ∂(μ.prod ρ)) * ∫ w, h w ∂ρ := by
      rw [← integral_prod_mul (fun y : Vec p × ℝ => g y.2 * f y.1) h]; congr 1; funext z; ring
    have e2 : (∫ y : Vec p × ℝ, g y.2 * f y.1 ∂(μ.prod ρ)) = (∫ x, f x ∂μ) * ∫ w, g w ∂ρ := by
      rw [← integral_prod_mul f g]; congr 1; funext y; ring
    rw [e1, e2]; ring
  have top1 : B ^ 4 * (B ^ 4 * M) ≤ (1 + M) * (1 + B ^ 4) ^ 2 := by nlinarith [mul_nonneg Bn Bn, mul_nonneg (mul_nonneg Bn Bn) Mn]
  have top2 : B ^ 4 * B ^ 4 ≤ (1 + M) * (1 + B ^ 4) ^ 2 := by nlinarith [mul_nonneg Bn Bn, mul_nonneg (mul_nonneg Bn Bn) Mn, mul_nonneg Bn Mn]
  have top3 : B ^ 4 ≤ (1 + M) * (1 + B ^ 4) ^ 2 := by nlinarith [mul_nonneg Bn Bn, mul_nonneg (mul_nonneg Bn Bn) Mn, mul_nonneg Bn Mn]
  have W4n : 0 ≤ ∫ w, w ^ 4 ∂ρ := integral_nonneg fun w => by positivity
  have sep2 : ∀ (g h : ℝ → ℝ),
      (∫ z : (Vec p × ℝ) × ℝ, h z.2 * g z.1.2 ∂((μ.prod ρ).prod ρ)) = (∫ w, h w ∂ρ) * (∫ w, g w ∂ρ) := by
    intro g h
    have := sep (fun _ => (1:ℝ)) g h
    simp only [mul_one, integral_const, measureReal_univ_eq_one, one_smul] at this
    exact this
  have sep1 : ∀ (h : ℝ → ℝ),
      (∫ z : (Vec p × ℝ) × ℝ, h z.2 ∂((μ.prod ρ).prod ρ)) = ∫ w, h w ∂ρ := by
    intro h
    have := sep (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) h
    simp only [mul_one, integral_const, measureReal_univ_eq_one, one_smul] at this
    exact this
  -- integrability of separable products
  have isep : ∀ (f : Vec p → ℝ) (g h : ℝ → ℝ), Integrable f μ → Integrable g ρ → Integrable h ρ →
      Integrable (fun z : (Vec p × ℝ) × ℝ => h z.2 * (g z.1.2 * f z.1.1)) ((μ.prod ρ).prod ρ) := by
    intro f g h hf hg hh
    have a := (hf.mul_prod hg).mul_prod hh
    refine a.congr (ae_of_all _ fun z => ?_); simp only; ring
  have isep2 : ∀ (g h : ℝ → ℝ), Integrable g ρ → Integrable h ρ →
      Integrable (fun z : (Vec p × ℝ) × ℝ => h z.2 * g z.1.2) ((μ.prod ρ).prod ρ) := by
    intro g h hg hh
    have := isep (fun _ => (1:ℝ)) g h (integrable_const _) hg hh
    simpa only [mul_one] using this
  have isep1 : ∀ (h : ℝ → ℝ), Integrable h ρ →
      Integrable (fun z : (Vec p × ℝ) × ℝ => h z.2) ((μ.prod ρ).prod ρ) := by
    intro h hh
    have := isep (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) h (integrable_const _) (integrable_const _) hh
    simpa only [mul_one] using this
  constructor
  · intro i; fin_cases i
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [trans _ (measurable_pi_apply _)]
        change (∫ z : (Vec p × ℝ) × ℝ, z.2 * (z.1.2 * X z.1.1) ∂((μ.prod ρ).prod ρ)) = 0
        rw [sep X (fun w => w) (fun w => w), zX]; ring
      · rw [trans _ ((measurable_pi_apply _).pow_const 2)]
        change (∫ z : (Vec p × ℝ) × ℝ, (z.2 * (z.1.2 * X z.1.1)) ^ 2 ∂((μ.prod ρ).prod ρ)) = 1
        simp_rw [mul_pow]; rw [sep (fun x => X x ^ 2) (fun w => w ^ 2) (fun w => w ^ 2), z1, w1]; ring
      · apply (mp.integrable_comp ((measurable_pi_apply (0:Fin 3)).pow_const 4).aestronglyMeasurable).mp
        change Integrable (fun z : (Vec p × ℝ) × ℝ => (z.2 * (z.1.2 * X z.1.1)) ^ 4) ((μ.prod ρ).prod ρ)
        simp_rw [mul_pow]; exact isep _ _ _ iX4 iW4 iW4
      · rw [trans _ ((measurable_pi_apply _).pow_const 4)]
        change (∫ z : (Vec p × ℝ) × ℝ, (z.2 * (z.1.2 * X z.1.1)) ^ 4 ∂((μ.prod ρ).prod ρ)) ≤ _
        simp_rw [mul_pow]; rw [sep (fun x => X x ^ 4) (fun w => w ^ 4) (fun w => w ^ 4)]
        refine le_trans ?_ top1
        exact mul_le_mul W4 (mul_le_mul W4 X04 (integral_nonneg fun x => by positivity) Bn)
          (mul_nonneg W4n (integral_nonneg fun x => by positivity)) Bn
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [trans _ (measurable_pi_apply _)]
        change (∫ z : (Vec p × ℝ) × ℝ, z.2 * z.1.2 ∂((μ.prod ρ).prod ρ)) = 0
        rw [sep2 (fun w => w) (fun w => w), zW]; ring
      · rw [trans _ ((measurable_pi_apply _).pow_const 2)]
        change (∫ z : (Vec p × ℝ) × ℝ, (z.2 * z.1.2) ^ 2 ∂((μ.prod ρ).prod ρ)) = 1
        simp_rw [mul_pow]; rw [sep2 (fun w => w ^ 2) (fun w => w ^ 2), w1]; ring
      · apply (mp.integrable_comp ((measurable_pi_apply (1:Fin 3)).pow_const 4).aestronglyMeasurable).mp
        change Integrable (fun z : (Vec p × ℝ) × ℝ => (z.2 * z.1.2) ^ 4) ((μ.prod ρ).prod ρ)
        simp_rw [mul_pow]; exact isep2 _ _ iW4 iW4
      · rw [trans _ ((measurable_pi_apply _).pow_const 4)]
        change (∫ z : (Vec p × ℝ) × ℝ, (z.2 * z.1.2) ^ 4 ∂((μ.prod ρ).prod ρ)) ≤ _
        simp_rw [mul_pow]; rw [sep2 (fun w => w ^ 4) (fun w => w ^ 4)]
        exact (mul_le_mul W4 W4 W4n Bn).trans top2
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [trans _ (measurable_pi_apply _)]
        change (∫ z : (Vec p × ℝ) × ℝ, z.2 ∂((μ.prod ρ).prod ρ)) = 0
        rw [sep1 (fun w => w), zW]
      · rw [trans _ ((measurable_pi_apply _).pow_const 2)]
        change (∫ z : (Vec p × ℝ) × ℝ, z.2 ^ 2 ∂((μ.prod ρ).prod ρ)) = 1
        rw [sep1 (fun w => w ^ 2), w1]
      · apply (mp.integrable_comp ((measurable_pi_apply (2:Fin 3)).pow_const 4).aestronglyMeasurable).mp
        change Integrable (fun z : (Vec p × ℝ) × ℝ => z.2 ^ 4) ((μ.prod ρ).prod ρ)
        exact isep1 _ iW4
      · rw [trans _ ((measurable_pi_apply _).pow_const 4)]
        change (∫ z : (Vec p × ℝ) × ℝ, z.2 ^ 4 ∂((μ.prod ρ).prod ρ)) ≤ _
        rw [sep1 (fun w => w ^ 4)]
        exact W4.trans top3
  · intro z
    let f := fun y : Vec 3 => (∑ i, z i * y i) ^ 2
    have avg : (∫ y, f y ∂(Q : Measure (Vec 3))) = ∑ i, z i ^ 2 := by
      rw [trans f (by dsimp [f]; fun_prop)]
      let q := fun x : Vec p => (z 0 * X x + z 1) ^ 2
      let l := fun x : Vec p => 2 * z 2 * (z 0 * X x + z 1)
      have point : ∀ x : (Vec p × ℝ) × ℝ, f (tripleVec j x) =
          (x.2 ^ 2 * (x.1.2 ^ 2 * q x.1.1) + x.2 ^ 2 * (x.1.2 * l x.1.1)) + z 2 ^ 2 * x.2 ^ 2 := by
        intro x; dsimp only [f, q, l]; simp [Fin.sum_univ_three, tripleVec, X]; ring
      simp_rw [point]
      have iq : Integrable q μ := by
        have e : q = fun x => z 0 ^ 2 * X x ^ 2 + (2 * z 0 * z 1) * X x + z 1 ^ 2 := by
          funext x; simp only [q]; ring
        rw [e]; exact ((iX2.const_mul _).add (iX.const_mul _)).add (integrable_const _)
      have il : Integrable l μ := by
        have e : l = fun x => (2 * z 2 * z 0) * X x + 2 * z 2 * z 1 := by
          funext x; simp only [l]; ring
        rw [e]; exact (iX.const_mul _).add (integrable_const _)
      have I1 : Integrable (fun x : (Vec p × ℝ) × ℝ => x.2 ^ 2 * (x.1.2 ^ 2 * q x.1.1)) ((μ.prod ρ).prod ρ) :=
        isep q (fun w => w ^ 2) (fun w => w ^ 2) iq iW2 iW2
      have I2 : Integrable (fun x : (Vec p × ℝ) × ℝ => x.2 ^ 2 * (x.1.2 * l x.1.1)) ((μ.prod ρ).prod ρ) :=
        isep l (fun w => w) (fun w => w ^ 2) il iW iW2
      have I3 : Integrable (fun x : (Vec p × ℝ) × ℝ => z 2 ^ 2 * x.2 ^ 2) ((μ.prod ρ).prod ρ) :=
        (isep1 (fun w => w ^ 2) iW2).const_mul _
      have I12 : Integrable (fun x : (Vec p × ℝ) × ℝ => x.2 ^ 2 * (x.1.2 ^ 2 * q x.1.1) + x.2 ^ 2 * (x.1.2 * l x.1.1))
        ((μ.prod ρ).prod ρ) := I1.add I2
      rw [integral_add I12 I3, integral_add I1 I2, sep q (fun w => w ^ 2) (fun w => w ^ 2),
        sep l (fun w => w) (fun w => w ^ 2),
        integral_const_mul (z 2 ^ 2) (fun x : (Vec p × ℝ) × ℝ => x.2 ^ 2), sep1 (fun w => w ^ 2)]
      have cq : (∫ x, q x ∂μ) = z 0 ^ 2 + z 1 ^ 2 := by
        have e : q = fun x => z 0 ^ 2 * X x ^ 2 + (2 * z 0 * z 1) * X x + z 1 ^ 2 := by
          funext x; simp only [q]; ring
        have i1' : Integrable (fun x => z 0 ^ 2 * X x ^ 2 + 2 * z 0 * z 1 * X x) μ :=
          (iX2.const_mul _).add (iX.const_mul _)
        rw [e]
        show ∫ x, (z 0 ^ 2 * X x ^ 2 + 2 * z 0 * z 1 * X x + z 1 ^ 2) ∂μ = _
        rw [integral_add i1' (integrable_const _),
          integral_add (iX2.const_mul _) (iX.const_mul _), integral_const_mul, integral_const_mul, zX, z1]
        simp
      rw [cq, w1, zW]; simp [Fin.sum_univ_three]
    change 1 * (∑ i, z i ^ 2) ≤ (∫ y, f y ∂(Q : Measure (Vec 3))) ∧ (∫ y, f y ∂(Q : Measure (Vec 3))) ≤ 1 * (∑ i, z i ^ 2)
    rw [avg, one_mul]; exact ⟨le_rfl, le_rfl⟩

theorem partialSN_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (X : κ → ℝ) :
    partialSN univ (X ∘ e) = partialSN univ X := by
  unfold partialSN; simp only [Function.comp_apply]
  rw [e.sum_comp (fun k => X k), e.sum_comp (fun k => X k ^ 2)]

theorem perpB_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (B X : κ → ℝ) :
    perpB (B ∘ e) (X ∘ e) = (perpB B X) ∘ e := by
  funext i; unfold perpB; simp only [Function.comp_apply]
  rw [e.sum_comp (fun k => X k * B k), e.sum_comp (fun k => B k ^ 2)]

theorem affineEnergy_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A B : κ → ℝ) :
    affineEnergy (A ∘ e) (B ∘ e) = affineEnergy A B := by
  unfold affineEnergy; simp only [Function.comp_apply]
  rw [e.sum_comp (fun k => A k * B k), e.sum_comp (fun k => B k ^ 2)]
  have h1 := partialSN_comp e (fun k => A k - (∑ i, A i * B i) / (∑ i, B i ^ 2) * B k)
  simp only [Function.comp_def] at h1
  rw [h1, partialSN_comp]

theorem affineEnergy2_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A B₁ B₂ : κ → ℝ) :
    affineEnergy2 (A ∘ e) (B₁ ∘ e) (B₂ ∘ e) = affineEnergy2 A B₁ B₂ := by
  unfold affineEnergy2
  rw [perpB_comp, perpB_comp, affineEnergy_comp, partialSN_comp]

/-- The three-direction statistic on the surviving rows has the iid law of the triple row. -/
theorem complement_triple_law {p n : ℕ} (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (j : Fin p) (I : Finset (Fin n)) (v : ℝ) :
    (Measure.pi fun _ : {i : Fin n // i ∉ I} => (tripleLaw P ν : Measure ((Vec p × ℝ) × ℝ))).real
      {x | v ≤ affineEnergy2 (fun i => (x i).2 * ((x i).1.2 * (x i).1.1 j)) (fun i => (x i).2 * (x i).1.2)
        (fun i => (x i).2)}
    = (sample (tripleVecLaw P ν j) (n - I.card)).real {x | v ≤ fitted3 x} := by
  classical
  let ι := {i : Fin n // i ∉ I}
  let m := n - I.card
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
  let Q := tripleVecLaw P ν j
  let μ : Measure (ι → (Vec p × ℝ) × ℝ) := Measure.pi fun _ : ι => (tripleLaw P ν : Measure ((Vec p × ℝ) × ℝ))
  let ρ : Measure (ι → Vec 3) := Measure.pi fun _ : ι => (Q : Measure (Vec 3))
  let f := fun x : ι → (Vec p × ℝ) × ℝ => fun i => tripleVec j (x i)
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Vec 3) e
  have fp : MeasurePreserving f μ ρ := measurePreserving_pi _ _ (fun _ => ⟨tripleVec_meas j, rfl⟩)
  have gp : MeasurePreserving g ρ (sample Q m) :=
    measurePreserving_piCongrLeft (fun _ : Fin m => (Q : Measure (Vec 3))) e
  let H : Set (Rows m 3) := {x | v ≤ fitted3 x}
  have hm : MeasurableSet H := measurableSet_le measurable_const
    (affineEnergy2_measurable (fun x : Rows m 3 => fun i => x i 0) (fun x => fun i => x i 1)
      (fun x => fun i => x i 2) (fun _ => by fun_prop) (fun _ => by fun_prop) (fun _ => by fun_prop))
  have ge : ∀ (x : ι → (Vec p × ℝ) × ℝ) (i : ι), g (f x) (e i) = tripleVec j (x i) := by
    intro x i; simp only [g, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; rfl
  have eq : (g ∘ f) ⁻¹' H = {x | v ≤ affineEnergy2 (fun i => (x i).2 * ((x i).1.2 * (x i).1.1 j))
      (fun i => (x i).2 * (x i).1.2) (fun i => (x i).2)} := by
    ext x; change (v ≤ fitted3 (g (f x))) ↔ _
    unfold fitted3
    rw [← affineEnergy2_comp e]
    have c : ∀ a : Fin 3, ((fun k => g (f x) k a) ∘ e) = fun i => tripleVec j (x i) a := by
      intro a; funext i; simp only [Function.comp_apply, ge]
    rw [c 0, c 1, c 2]; rfl
  have h : μ ((g ∘ f) ⁻¹' H) = sample Q m H := (gp.comp fp).measure_preimage hm.nullMeasurableSet
  rw [eq] at h; exact congrArg ENNReal.toReal h

theorem space3Price_nonneg (M : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t + 1) (hM : 0 ≤ M) :
    0 ≤ space3Price M m t := by
  unfold space3Price
  have cc : 0 ≤ canonicalConstant := by unfold canonicalConstant; positivity
  have u0 : 0 ≤ 2 * ((t + 1) / sqrt ((m:ℝ) / 4)) := mul_nonneg (by norm_num) (div_nonneg ht (sqrt_nonneg _))
  refine add_nonneg (by positivity) (div_nonneg (mul_nonneg (pow_nonneg u0 3) ?_) (exp_pos _).le)
  positivity

/-- Each two-direction leave-two tail is bounded by the three-dimensional price. -/
theorem triple_leave_two_le {n p : ℕ} [NeZero n] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) {M κ K B t : ℝ} (data : dataClass P M κ K) (weights : weightClass ν B)
    (hn : 3 ≤ n) (tp : 0 < t) (j : Fin p) :
    affine2LeaveTwoTail (tripleLaw P ν) n (fun z => z.2 * (z.1.2 * z.1.1 j)) (fun z => z.2 * z.1.2)
      Prod.snd (t ^ 2 + 2) ≤
      max (space3Price ((1 + M) * (1 + B ^ 4) ^ 2) (n - 1) t)
        (space3Price ((1 + M) * (1 + B ^ 4) ^ 2) (n - 2) t) := by
  classical
  set V := (1 + M) * (1 + B ^ 4) ^ 2
  have Mn : 0 ≤ M := (integral_nonneg (μ := (P : Measure (Vec p))) (fun x => show 0 ≤ x j ^ 4 by positivity)).trans
    (data.1 j).2.2.2
  have Vn : 0 ≤ V := by positivity
  apply Finset.sup'_le; intro I _
  split_ifs with h
  · rw [complement_triple_law]
    have small : I.card ≤ 2 := by omega
    haveI : NeZero (n - I.card) := ⟨by omega⟩
    have sub : {x : Rows (n - I.card) 3 | t ^ 2 + 2 - (I.card:ℝ) ≤ fitted3 x} ⊆ {x | t ^ 2 ≤ fitted3 x} := by
      intro x hx; have ct : (I.card:ℝ) ≤ 2 := by exact_mod_cast small
      exact (show t ^ 2 ≤ t ^ 2 + 2 - (I.card:ℝ) from by linarith only [ct]).trans hx
    apply ((measureReal_mono sub).trans (fitted3_tail (tripleVecLaw P ν j) (tripleVec_data P ν j data weights) tp)).trans
    rcases h with h | h
    · rw [h]; exact le_max_left ..
    · rw [h]; exact le_max_right ..
  · exact (space3Price_nonneg V (n - 1) (by linarith) Vn).trans (le_max_left ..)

/-- **Mean of the extra deletions, explicit.** -/
theorem XD_mean_explicit {n p : ℕ} [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) {M κ K M₆ B c₁ s t : ℝ} (data : Section811.dataClass6 P M κ K M₆)
    (weights : weightClass ν B) (cp : 0 < c₁) (cu : c₁ ≤ 1/2) (ru : rate n p ≤ 1) (hn : 3 ≤ n)
    (tp : 0 < t) (hs : 0 ≤ s) (hst : s ^ 2 = t ^ 2 + 2) :
    ∫ x, (∫ w, XDfun ν c₁ x s w ∂(sample ν n)) ∂(sample P n) ≤
      price6 n p M₆ c₁ * ((p:ℝ) * max (space3Price ((1 + M) * (1 + B ^ 4) ^ 2) (n - 1) t)
        (space3Price ((1 + M) * (1 + B ^ 4) ^ 2) (n - 2) t)) := by
  refine (XD_mean_le P ν data cp cu ru hs).trans ?_
  have M6n : 0 ≤ M₆ := (integral_nonneg (μ := (P : Measure (Vec p)))
    (fun x => show 0 ≤ x (0 : Fin p) ^ 6 by positivity)).trans (data.2 0).2
  have p6 : 0 ≤ price6 n p M₆ c₁ := by unfold price6; positivity
  apply mul_le_mul_of_nonneg_left _ p6
  rw [hst]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => triple_leave_two_le P ν data.1 weights hn tp j)

end OrdinaryWildThreeHalves
end
end
