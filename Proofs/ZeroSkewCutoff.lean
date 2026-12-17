import Self_Normalized_Bootstrap

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.ZeroSkewCutoff
open SelfNormalized.EndpointVariance SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.ProjectionDisk

private theorem clip_power_integrable {p : ℕ} (P : RowLaw p) (j : Fin p) {τ : ℝ}
    (ht : 0 ≤ τ) (k : ℕ) : Integrable (fun x : Vec p => (truncate τ (x j))^k) (P : Measure _) := by
  have M : Measurable (fun x : Vec p => truncate τ (x j)) := by
    unfold truncate; exact (measurable_pi_apply j).ite
      (measurableSet_le (measurable_pi_apply j).abs measurable_const) measurable_const
  apply (integrable_const (μ:=(P : Measure _)) (τ^k)).mono' (M.pow_const k).aestronglyMeasurable
  apply ae_of_all;intro x
  rw [Real.norm_eq_abs,abs_pow];apply pow_le_pow_left₀ (abs_nonneg _)
  unfold truncate;split_ifs with hx
  · exact hx
  · simpa using ht

private theorem difference {p d : ℕ} [NeZero d] (P : RowLaw p) (j : Fin p) {q M τ : ℝ}
    (ht : 0 < τ) (hq : 0 ≤ q) (hd : (d : ℝ) ≤ q) (mom : momentBound P q M) :
    |(∫ x : Vec p,(truncate τ (x j))^d ∂(P : Measure _))-(∫ x : Vec p,(x j)^d ∂(P : Measure _))| ≤
      τ^((d:ℝ)-q)*d*M := by
  have z := (mixed_cutoff_moments (d:=d) P (fun _ => j) ht hq mom).1 hd
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at z
  have ic := clip_power_integrable P j ht.le d
  have ir : Integrable (fun x : Vec p => (x j)^d) (P : Measure _) := by
    convert ic.sub z.1 using 1;ext x;simp
  rw [←integral_sub ic ir]
  exact (abs_integral_le_integral_abs).trans z.2

/-- Under a zero third marginal moment, the actual centered hard-truncation has third
moment of size O(τ^(3-q)), uniformly in the choice of coordinate. -/
theorem centered_skew {p : ℕ} (P : RowLaw p) (j : Fin p) {q M τ : ℝ}
    (ht : 1 ≤ τ) (hq : 3 ≤ q) (mom : momentBound P q M) (std : standardRows P)
    (hz : (∫ x : Vec p,(x j)^3 ∂(P : Measure _))=0) :
    let μ := (P : Measure (Vec p))
    let U := fun x : Vec p => truncate τ (x j)
    let m := ∫ x,U x ∂μ
    |∫ x,(U x-m)^3 ∂μ| ≤ 8*M*τ^(3-q) := by
  intro μ U m
  have hτ : 0 < τ := by linarith
  have hq0 : 0 ≤ q := by linarith
  have M0 : 0 ≤ M := (integral_nonneg (fun x:Vec p => Real.rpow_nonneg (abs_nonneg (x j)) q)).trans (mom j).2
  have d1 := difference (d:=1) P j hτ hq0 (by norm_num;linarith) mom
  have d2 := difference (d:=2) P j hτ hq0 (by norm_num;linarith) mom
  have d3 := difference (d:=3) P j hτ hq0 (by simpa using hq) mom
  simp only [Nat.cast_one,pow_one,(std j).1,sub_zero,mul_one] at d1
  simp only [Nat.cast_ofNat,hz,sub_zero] at d3
  let V := ∫ x,U x^2 ∂μ
  have V0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have i2 : Integrable (fun x => U x^2) μ := clip_power_integrable P j hτ.le 2
  have i3 : Integrable (fun x => U x^3) μ := clip_power_integrable P j hτ.le 3
  have ix := (mixed_cutoff_moments (d:=2) P (fun _ => j) hτ hq0 mom).1 (by norm_num;linarith)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ix
  have iy2 : Integrable (fun x : Vec p => (x j)^2) μ := by
    convert i2.sub ix.1 using 1;ext x;simp [U]
  have e2 : (∫ x : Vec p,(x j)^2 ∂μ)=1 := by simpa [correl,pow_two,μ] using (std j).2
  have V1 : V ≤ 1 := by
    rw [←e2];apply integral_mono i2 iy2;intro x
    dsimp [U];unfold truncate;split_ifs with hx
    · rfl
    · simpa using sq_nonneg (x j)
  have i1 : Integrable U μ := by simpa [μ,U] using clip_power_integrable P j hτ.le 1
  have mv : |m| ≤ 1 := by
    apply (abs_integral_le_integral_abs).trans
    calc
      (∫ x, |U x| ∂μ) ≤ ∫ x, (1+(U x)^2)/2 ∂μ := by
        apply integral_mono i1.abs (((integrable_const _).add i2).div_const _)
        intro x;change |U x| ≤ (1+(U x)^2)/2;nlinarith [sq_nonneg (|U x|-1),sq_abs (U x)]
      _ = (1+V)/2 := by rw [integral_div, integral_add (integrable_const _) i2];simp [V,μ]
      _ ≤ 1 := by linarith
  have small : |m| ≤ M*τ^(3-q) := by
    apply d1.trans
    have e := Real.rpow_le_rpow_of_exponent_le ht (show 1-q≤3-q by linarith)
    nlinarith [mul_le_mul_of_nonneg_right e M0]
  have sk := show |∫ x,U x^3 ∂μ| ≤ 3*M*τ^(3-q) by dsimp [U,μ];linarith [d3]
  have poly (x : Vec p) : (U x-m)^3 = U x^3-(3*m)*(U x)^2+(3*m^2)*U x-m^3 := by ring
  simp_rw [poly]
  have ip : Integrable (fun x => U x^3-3*m*U x^2+3*m^2*U x) μ := (i3.sub (i2.const_mul (3*m))).add (i1.const_mul (3*m^2))
  have ips : Integrable (fun x => U x^3-3*m*U x^2) μ := i3.sub (i2.const_mul (3*m))
  rw [integral_sub ip (integrable_const _),
      integral_add ips (i1.const_mul (3*m^2)),integral_sub i3 (i2.const_mul (3*m)),
      integral_const_mul,integral_const_mul,integral_const]
  simp only [measureReal_univ_eq_one,one_smul]
  change |(∫ x,U x^3 ∂μ)-3*m*V+3*m^2*m-m^3| ≤ _
  rw [show (∫ x,U x^3 ∂μ)-3*m*V+3*m^2*m-m^3=(∫ x,U x^3 ∂μ)+(-(3*m*V))+2*m^3 by ring]
  apply (abs_add_le ..).trans
  apply (add_le_add_right (abs_add_le ..) _).trans
  rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg V0];norm_num
  have m2 := mul_le_mul_of_nonneg_left mv (abs_nonneg m)
  have m3 := mul_le_mul_of_nonneg_left mv (sq_nonneg |m|)
  have mz := mul_le_mul_of_nonneg_left V1 (abs_nonneg m)
  nlinarith

/-- The clipped standard deviation is uniformly separated from zero, and centering and
rescaling preserve the cutoff order of the signed third moment. The last hypothesis is a
numerical cutoff-size condition that tends to zero for any fixed M and q>3. -/
theorem standardized_skew {p : ℕ} (P : RowLaw p) (j : Fin p) {q M τ : ℝ}
    (ht : 1 ≤ τ) (hq : 3 ≤ q) (mom : momentBound P q M) (std : standardRows P)
    (hz : (∫ x : Vec p,(x j)^3 ∂(P : Measure _))=0)
    (large : 2*M*τ^(2-q)+(M*τ^(1-q))^2 ≤ 3/4) :
    let μ := (P : Measure (Vec p))
    let U := fun x : Vec p => truncate τ (x j)
    let m := ∫ x,U x ∂μ
    let σ := sqrt (∫ x,(U x-m)^2 ∂μ)
    (1/2:ℝ) ≤ σ ∧ |∫ x,((U x-m)/σ)^3 ∂μ| ≤ 64*M*τ^(3-q) := by
  intro μ U m σ
  have tp : 0<τ := by linarith
  have i2 : Integrable (fun x=>U x^2) μ := clip_power_integrable P j tp.le 2
  have i1 : Integrable U μ := by simpa [U,μ] using clip_power_integrable P j tp.le 1
  have e2 : (∫ x : Vec p,(x j)^2 ∂μ)=1 := by simpa [correl,pow_two,μ] using (std j).2
  have eb := difference (d:=2) P j tp (by linarith) (by norm_num;linarith) mom
  have mb := difference (d:=1) P j tp (by linarith) (by norm_num;linarith) mom
  change |(∫ x,U x^2 ∂μ)-(∫ x : Vec p,(x j)^2 ∂μ)| ≤ _ at eb
  rw [e2] at eb
  simp only [pow_one,(std j).1,sub_zero,Nat.cast_one,mul_one] at mb
  have m0 : |m| ≤ M*τ^(1-q) := by dsimp [m,U,μ];linarith [mb]
  have ms := pow_le_pow_left₀ (abs_nonneg m) m0 2
  rw [sq_abs] at ms
  have var : (∫ x,(U x-m)^2 ∂μ)=(∫ x,U x^2 ∂μ)-m^2 := by
    have poly x : (U x-m)^2 = U x^2-(2*m)*U x + m^2 := by ring
    simp_rw [poly]
    have i : Integrable (fun x=>U x^2-(2*m)*U x) μ := i2.sub (i1.const_mul _)
    rw [integral_add i (integrable_const _),integral_sub i2 (i1.const_mul _),integral_const_mul,integral_const]
    simp only [measureReal_univ_eq_one,one_smul];change _-2*m*m+m^2=_;ring
  have σlow : (1/2:ℝ) ≤ σ := by
    have v0 : 1/4 ≤ ∫ x,(U x-m)^2 ∂μ := by
      rw [var];norm_num at eb;nlinarith [(abs_le.mp eb).1]
    dsimp [σ];apply (le_sqrt (by norm_num) (by linarith)).mpr;nlinarith
  refine ⟨σlow,?_⟩
  have σpos : 0<σ := by linarith
  have σ3 : (1/2:ℝ)^3≤σ^3 := pow_le_pow_left₀ (by norm_num) σlow 3
  have sk := centered_skew P j ht hq mom std hz
  change |∫ x,(U x-m)^3 ∂μ|≤8*M*τ^(3-q) at sk
  have nonneg : 0≤M*τ^(3-q) := by nlinarith [abs_nonneg (∫ x,(U x-m)^3 ∂μ)]
  simp_rw [div_pow,integral_div,abs_div,abs_of_pos (pow_pos σpos 3)]
  apply (div_le_iff₀ (pow_pos σpos 3)).mpr
  have hmul := mul_le_mul_of_nonneg_left σ3 nonneg
  nlinarith

/-- The two pieces of the Sang--Ge remainder add to one q-moment envelope,
including at the cutoff equality. Here t is the standardized inverse frequency. -/
theorem fractional_split {p : ℕ} (P : RowLaw p) (j : Fin p) {t q M : ℝ}
    (ht : 0<t) (q3 : 3≤q) (q4 : q≤4) (mom : momentBound P q M) :
    (∫ x : Vec p, (if t < |x j| then (|x j|/t)^3 else (|x j|/t)^4) ∂(P:Measure _))
      ≤ t^(-q)*M := by
  let F := fun x : Vec p => if t < |x j| then (|x j|/t)^3 else (|x j|/t)^4
  let G := fun x : Vec p => t^(-q)*|x j|^q
  have gt : 0≤t^(-q) := Real.rpow_nonneg ht.le _
  have gi : Integrable G (P:Measure _) := (mom j).1.const_mul _
  have bme : Measurable (fun x : Vec p => |x j|/t) := (measurable_pi_apply j).abs.div_const _
  have me : Measurable F := (bme.pow_const 3).ite (measurableSet_lt measurable_const (measurable_pi_apply j).abs) (bme.pow_const 4)
  have nn x : 0≤F x := by dsimp [F];split_ifs <;> positivity
  have point x : F x ≤ G x := by
    have eq : (|x j|/t)^q = G x := by dsimp [G];rw [Real.div_rpow (abs_nonneg _) ht.le,Real.rpow_neg ht.le];ring
    rw [←eq];dsimp [F];split_ifs with h
    · have u1 : 1≤|x j|/t := (le_div_iff₀ ht).mpr (by simpa using h.le)
      rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_le u1;norm_num;exact q3
    · have u1 : |x j|/t≤1 := (div_le_iff₀ ht).mpr (by simpa using le_of_not_gt h)
      by_cases z : 0 < |x j|/t
      · rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_ge z u1;norm_num;exact q4
      · have eq0 : |x j|/t=0 := le_antisymm (le_of_not_gt z) (by positivity)
        rw [eq0,zero_pow (by decide : 4≠0),Real.zero_rpow (by linarith : q≠0)]
  have fi := gi.mono' me.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (nn x)];exact point x)
  apply (integral_mono fi gi point).trans
  dsimp [G];rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (mom j).2 gt

/-- A centered clipped third moment at threshold x carries the same n τ^(-q)
charge as one deleted row, even if x^3/√n itself tends to infinity. -/
theorem skew_exponent {n x τ q g C : ℝ} (hn : 0<n) (hx : 0≤x) (ht : 0<τ)
    (hg : |g| ≤ C*τ^(3-q)) :
    x^3*|g|/sqrt n ≤ C*(n*τ^(-q))*(x*τ/sqrt n)^3 := by
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (pow_nonneg hx 3)) (sqrt_nonneg n)
  apply h.trans_eq
  have rt : τ^(3-q)=τ^3*τ^(-q) := by rw [sub_eq_add_neg,Real.rpow_add ht,←Real.rpow_natCast τ 3];norm_num
  rw [rt];field_simp [ne_of_gt (sqrt_pos.mpr hn)];rw [show (sqrt n)^3=n*sqrt n by rw [pow_succ,sq_sqrt hn.le]];ring

end SelfNormalized.ZeroSkewCutoff
end
