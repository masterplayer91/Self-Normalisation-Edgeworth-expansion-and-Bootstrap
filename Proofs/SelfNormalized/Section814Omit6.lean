/-
  Deletion price of the kept-column rule under a SIXTH moment (Theorem 4.2 without
  sub-Gaussianity): copies of Debraj's `omitted_restricted_price` and the joint-law deletion
  bound with the sixth-moment hit and middle means, `n M₆/t₂⁶ + n²(M₆/t₁⁶)²/2 + 2(M₆/t₀⁴)²/h²`.
  With `t₂ = c√(n/D)` this is about `M₆ D³/(c⁶ n²)`, so the kept-column constant `c` may shrink.
-/
import SelfNormalized.Section814WeightCorr

section
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

theorem on_score_markov6 {Ω:Type*} [MeasurableSpace Ω] {n:ℕ} (μ:Measure Ω)
    [IsFiniteMeasure μ] (g:Fin n→Ω→ℝ) (gm:∀i,Measurable (g i)) (h:ℝ) (hp:0<h)
    (gn:∀i x,0≤g i x) (gc:∀i x,g i x≤h/2) :
    μ.real {x|h≤∑i,g i x} ≤ 2*(∫x,(∑i,∑j∈univ.erase i,g i x*g j x) ∂μ)/h^2 := by
  let F:=fun x=>∑i,∑j∈univ.erase i,g i x*g j x
  have fn(x):0≤F x:=sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (gn i x) (gn j x)
  have gi(i j):Integrable (fun x=>g i x*g j x) μ:=int_bdd μ ((gm i).mul (gm j)) (V:=(h/2)^2) (fun x=>by
    rw [abs_of_nonneg (mul_nonneg (gn _ _) (gn _ _)),sq]; exact mul_le_mul (gc _ _) (gc _ _) (gn _ _) (by positivity))
  have fi:Integrable F μ:=integrable_finset_sum _ fun i _=>integrable_finset_sum _ fun j _=>gi i j
  have sub:{x|h≤∑i,g i x}⊆{x|h^2≤2*F x}:=fun x hx=>middle_witness hp (fun i=>gn i x) (fun i=>gc i x) hx
  have b:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun x=>2*F x)
    (ae_of_all μ fun x=>mul_nonneg (by norm_num) (fn x)) (fi.const_mul 2) (h^2)
  rw [integral_const_mul] at b
  apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
  rw [mul_comm];exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) (sq_nonneg h)).trans b

/-- Price of a deletion on any event controlled by measurable complementary-row events. -/

theorem omitted_restricted_price6 {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (n:ℕ) (hn:0<n) (X:α→ℝ) (xm:Measurable X) (H:Set (Fin n→α)) (hm:MeasurableSet H) (M τ h t₀ t₁ t₂:ℝ)
    (budget:complementBudget P n H τ) (tn:0≤τ)
    (hp:0<h) (p₀:0<t₀) (p₁:0<t₁) (p₂:0<t₂) (cap:t₁^2/(n:ℝ)≤h/2)
    (fi:Integrable (fun y=>X y^6) (P:Measure α)) (fourth:(∫y,X y^6 ∂(P:Measure α))≤M) :
    (sample P n).real {x| omitted (fun i=>X (x i)) t₀ t₁ t₂ h ∧ x∈H}
    ≤ ((n:ℝ)*(M/t₂^6)+((n:ℝ)*((n-1:ℕ):ℝ)/2)*(M/t₁^6)^2+2*(M/t₀^4)^2/h^2)*τ := by
  let μ:=(sample P n).restrict H
  have np:0<(n:ℝ):=Nat.cast_pos.mpr hn
  let f:=fun t z=>hit t (X z)
  have fm(t):Measurable (f t):=Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp xm)) measurable_const measurable_const
  have fn(t z):0≤f t z:=by dsimp [f,hit];split_ifs <;> norm_num
  have fc(t z):f t z≤1:=by dsimp [f,hit];split_ifs <;> norm_num
  have fh(t)(pt:0<t):(∫y,f t y ∂(P:Measure α))≤M/t^6:=by
    have b(y):t^6*f t y≤X y^6:=by
      dsimp only [f,hit];split_ifs with h
      · rw [mul_one];exact (pow_le_pow_left₀ pt.le h.le 6).trans_eq (by rw [←abs_pow,abs_of_nonneg (by positivity)])
      · simp [show 0≤X y^6 by positivity]
    have ii:=int_bdd (P:Measure α) (fm t) (fun x=>by rw [abs_of_nonneg (fn t x)];exact fc t x)
    have d:=(integral_mono (ii.const_mul _) fi b).trans fourth
    rw [integral_const_mul] at d;exact (le_div_iff₀ (pow_pos pt 6)).mpr (by linarith only [d])
  let g:=fun x=>middle n t₀ t₁ (X x)
  have gm:Measurable g:=Measurable.ite ((measurableSet_lt measurable_const (continuous_abs.measurable.comp xm)).inter
    (measurableSet_le (continuous_abs.measurable.comp xm) measurable_const)) ((xm.pow_const 2).div_const _) measurable_const
  have gn(x):0≤g x:=by dsimp [g,middle];split_ifs <;> positivity
  have gc(x):g x≤h/2:=by
    dsimp only [g,middle];split_ifs with hx
    · refine (div_le_div_of_nonneg_right ?_ np.le).trans cap
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx.2 2
    · positivity
  let m:=∫z,g z ∂(P:Measure α)
  have mn:0≤m:=integral_nonneg gn
  have mmean:(n:ℝ)*m≤M/t₀^4:=by
    have pt(x):((n:ℝ)*t₀^4)*g x≤X x^6:=by
      dsimp only [g,middle];split_ifs with hx
      · rw [show ((n:ℝ)*t₀^4)*(X x^2/n)=t₀^4*X x^2 by field_simp;ring]
        have v:=pow_le_pow_left₀ p₀.le hx.1.le 4
        rw [show |X x|^4 = X x^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at v
        simpa only [←pow_add] using mul_le_mul_of_nonneg_right v (sq_nonneg (X x))
      · simp [show 0≤X x^6 by positivity]
    have ii:=int_bdd (P:Measure α) gm (fun x=>by rw [abs_of_nonneg (gn x)];exact gc x)
    have b:=(integral_mono (ii.const_mul _) fi pt).trans fourth;rw [integral_const_mul] at b
    apply (le_div_iff₀ (pow_pos p₀ 4)).mpr
    change _*(∫z,g z ∂(P:Measure α))*_≤_;convert b using 1;ring
  let A: Set (Fin n→α):={x|1≤∑i,f t₂ (x i)}
  let B: Set (Fin n→α):={x|2≤∑i,f t₁ (x i)}
  let E: Set (Fin n→α):={x|h≤∑i,g (x i)}
  have ba:μ.real A≤((n:ℝ)*(M/t₂^6))*τ:=by
    have e:=(restricted_witness_integrals P n H (f t₂) (fm _) budget (fn _) (fc _)).1
    have m:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun x=>∑i,f t₂ (x i))
      (ae_of_all _ fun x=>sum_nonneg fun i _=>fn _ _) (integrable_finset_sum _ fun i _=>int_bdd μ ((fm _).comp (measurable_pi_apply i))
        (fun x=>by rw [abs_of_nonneg (fn _ _)];exact fc _ _)) 1
    rw [one_mul] at m;exact (m.trans e).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fh _ p₂) np.le) tn)
  have bb:μ.real B≤(((n:ℝ)*((n-1:ℕ):ℝ)/2)*(M/t₁^6)^2)*τ:=by
    have e:=(restricted_witness_integrals P n H (f t₁) (fm _) budget (fn _) (fc _)).2
    have b:=on_score_markov6 (n:=n) μ (fun i x=>f t₁ (x i)) (fun i=>(fm _).comp (measurable_pi_apply i)) 2 (by norm_num)
      (fun i x=>fn _ (x i)) (fun i x=>by simpa using fc t₁ (x i))
    have a:=pow_le_pow_left₀ (integral_nonneg (fn t₁)) (fh _ p₁) 2
    have p:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (show 0≤(n:ℝ)*((n-1:ℕ):ℝ) by positivity)) tn
    change μ.real B≤ (2*_) / 2^2 at b
    linarith only [b,e,p]
  have be:μ.real E≤(2*(M/t₀^4)^2/h^2)*τ:=by
    have e:=(restricted_witness_integrals P n H g gm budget gn gc).2
    have b:=on_score_markov6 (n:=n) μ (fun i x=>g (x i)) (fun i=>gm.comp (measurable_pi_apply i)) h hp
      (fun i x=>gn (x i)) (fun i x=>gc (x i))
    have pow:=pow_le_pow_left₀ (mul_nonneg np.le mn) mmean 2
    have nn:((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast Nat.sub_le n 1
    have sq: (n:ℝ)*((n-1:ℕ):ℝ)*m^2≤((n:ℝ)*m)^2:=by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nn np.le) (sq_nonneg m)]
    have endB:=e.trans (mul_le_mul_of_nonneg_right (sq.trans pow) tn)
    exact b.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left endB (by norm_num : (0:ℝ)≤2)) (sq_nonneg h)).trans_eq (by ring))
  let O: Set (Fin n→α):={x|omitted (fun i=>X (x i)) t₀ t₁ t₂ h}
  have sub:O⊆A∪B∪E:=by rintro x (ha|hb|he);exact Or.inl (Or.inl ha);exact Or.inl (Or.inr hb);exact Or.inr he.le
  change (sample P n).real (O∩H)≤_
  rw [←measureReal_restrict_apply' hm]
  exact (measureReal_mono (μ:=μ) sub).trans (((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add ba bb)) be)).trans_eq (by ring))


theorem affine_tail_nonneg6 {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) (n:ℕ) (A B:α→ℝ) (v:ℝ):
    0≤affineLeaveTwoTail P n A B v:=by
  unfold affineLeaveTwoTail
  apply le_trans (b:=_) _ (Finset.le_sup' _ (mem_univ (∅:Finset (Fin n))))
  simp

/-- Sixth-moment deletion price at the kept-column cutoffs of `omittedColumn c`. -/
noncomputable def price6 (n p : ℕ) (M c : ℝ) : ℝ :=
  let D := logSize n p
  let m : ℝ := truncOrder (rate n p)
  (n:ℝ)*(M/(c*√(n:ℝ)/√D)^6) + ((n:ℝ)*((n-1:ℕ):ℝ)/2)*(M/(c*√(n:ℝ)/(m*√D))^6)^2 +
    2*(M/(c*√(n:ℝ)/(m*D))^4)^2/(1/(m*D))^2

theorem random_center_deletion6 {α:Type*} [MeasurableSpace α] {n p:ℕ} [NeZero n] [NeZero p]
    (P:ProbabilityMeasure α) (X A B:α→ℝ) (xm:Measurable X) (am:Measurable A) (bm:Measurable B)
    (center:(Fin n→α)→ℝ) (cm:Measurable center) (v:ℝ) {M c:ℝ} (cp:0<c) (cu:c≤1/2)
    (ru:rate n p≤1) (fi:Integrable (fun x=>X x^6) (P:Measure α)) (sixth:(∫x,X x^6 ∂(P:Measure α))≤M) :
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    (sample P n).real {x|omitted (fun i=>X (x i)) (c*√(n:ℝ)/(m*D)) (c*√(n:ℝ)/(m*√D))
      (c*√(n:ℝ)/√D) (1/(m*D)) ∧ v≤(partialSN univ (fun i=>A (x i)-center x*B (x i)))^2}
      ≤ price6 n p M c*affineLeaveTwoTail P n A B v := by
  intro D m
  have hm:MeasurableSet {x:Fin n→α|v≤(partialSN univ (fun i=>A (x i)-center x*B (x i)))^2}:=by
    apply measurableSet_le measurable_const;unfold partialSN;fun_prop
  let r:=rate n p
  have D1 : 1≤D := logSize_ge_one n p
  have Dp : 0<D := by linarith
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have rp : 0<r := div_pos (Real.rpow_pos_of_pos Dp _) (sqrt_pos.mpr np)
  have m1 : 1≤m := by
    have y1 : 1≤log (exp 1/r) := by
      rw [Real.log_div (exp_pos _).ne' rp.ne',Real.log_exp]
      linarith [Real.log_nonpos rp.le ru]
    have h : (1:ℕ) ≤ truncOrder r := Nat.one_le_ceil_iff.mpr (by linarith)
    change (1:ℝ) ≤ (truncOrder r:ℝ)
    exact_mod_cast h
  have mp : 0<m := by linarith
  have cap : (c*√(n:ℝ)/(m*√D))^2/(n:ℝ) ≤ (1/(m*D))/2 := by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt Dp.le,sq_sqrt np.le]
    have e : c^2*(n:ℝ)/(m^2*D)/(n:ℝ) = c^2/(m^2*D) := by field_simp; ring
    rw [e]
    have b : 2*c^2 ≤ m := by nlinarith [mul_nonneg cp.le (sub_nonneg.mpr cu)]
    rw [div_div]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (mul_nonneg mp.le Dp.le) (sub_nonneg.mpr b)]
  exact omitted_restricted_price6 P n hn X xm _ hm M _ (1/(m*D)) (c*√(n:ℝ)/(m*D)) (c*√(n:ℝ)/(m*√D))
    (c*√(n:ℝ)/√D) (affine_complement_budget P n A B am bm center v) (affine_tail_nonneg6 P n A B v)
    (by positivity) (by positivity) (by positivity) (by positivity) cap fi sixth

/-- **Joint-law deletion bound under a sixth moment** (analogue of `discarded_ordinary_winners`). -/
theorem discarded_ordinary_winners6 {n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (ν:ProbabilityMeasure ℝ) {M κ K M₆ c:ℝ} (data:Section811.dataClass6 P M κ K M₆) (cp:0<c) (cu:c≤1/2)
    (ru:rate n p≤1) (v:ℝ):
    ((sample P n).prod (sample ν n)).real
      {z|∃j:Fin p,z.1∈omittedColumn c j ∧ v≤(column (resample z.1 z.2) j)^2} ≤
      price6 n p M₆ c*
      (∑j:Fin p,affineLeaveTwoTail (dataWeightLaw P ν) n (fun z=>z.2*z.1 j) Prod.snd v) := by
  let Q:=dataWeightLaw P ν
  let e:=MeasurableEquiv.arrowProdEquivProdArrow (Vec p) ℝ (Fin n)
  have mp:MeasurePreserving e (sample Q n) ((sample P n).prod (sample ν n)):=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _:Fin n=>(P:Measure (Vec p))) (fun _:Fin n=>(ν:Measure ℝ))
  let E:=fun j:Fin p=>{z:Rows n p×Vec n|z.1∈omittedColumn c j ∧ v≤(column (resample z.1 z.2) j)^2}
  have one(j:Fin p): ((sample P n).prod (sample ν n)).real (E j)≤
      price6 n p M₆ c*affineLeaveTwoTail Q n (fun z=>z.2*z.1 j) Prod.snd v:=by
    let X:=fun z:Vec p×ℝ=>z.1 j
    let A:=fun z:Vec p×ℝ=>z.2*z.1 j
    let C:=fun x:Fin n→Vec p×ℝ=>(∑i,X (x i))/n
    have xi:Integrable (fun z=>X z^6) (Q:Measure (Vec p×ℝ)):=by
      simpa only [mul_one,X,Q,dataWeightLaw] using (data.2 j).1.mul_prod (integrable_const (μ:=(ν:Measure ℝ)) (1:ℝ))
    have mom:(∫z,X z^6 ∂(Q:Measure (Vec p×ℝ)))≤M₆:=by
      change (∫z:Vec p×ℝ,z.1 j^6 ∂(P:Measure (Vec p)).prod (ν:Measure ℝ))≤M₆
      rw [integral_fun_fst (fun x:Vec p=>x j^6),measureReal_univ_eq_one,one_smul]
      exact (data.2 j).2
    have he:=random_center_deletion6 (n:=n) (p:=p) Q X A Prod.snd (by dsimp [X];fun_prop) (by dsimp [A];fun_prop)
      measurable_snd C (by dsimp only [C,X];fun_prop) v cp cu ru xi mom
    have eq:e ⁻¹' E j = {x|((e x).1∈omittedColumn c j) ∧ v≤(partialSN univ (fun i=>A (x i)-C x*(x i).2))^2}:=by
      ext x;change (_∧ v≤(column (resample (e x).1 (e x).2) j)^2)↔_
      have id(i:Fin n):resample (e x).1 (e x).2 i j=A (x i)-C x*(x i).2:=by dsimp [resample,e,A,C,X,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow];ring
      simp only [column,partialSN,id,mem_setOf_eq,MeasurableEquiv.coe_mk]
    unfold Measure.real;rw [←mp.map_eq,MeasurableEquiv.map_apply,eq]
    exact he
  have sub:{z:Rows n p×Vec n|∃j:Fin p,z.1∈omittedColumn c j ∧ v≤(column (resample z.1 z.2) j)^2}⊆⋃j,E j:=
    fun _ ⟨j,h⟩=>mem_iUnion.mpr ⟨j,h⟩
  rw [mul_sum];exact ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le E)).trans (sum_le_sum fun j _=>one j)

/-- Explicit size of the sixth-moment deletion price. -/
theorem price6_le {n p : ℕ} [NeZero n] [NeZero p] {M c : ℝ} (hM : 0 ≤ M) (cp : 0 < c) :
    let D := logSize n p
    let m : ℝ := truncOrder (rate n p)
    price6 n p M c ≤ M * D ^ 3 / (c ^ 6 * n ^ 2) + M ^ 2 * m ^ 12 * D ^ 6 / (2 * c ^ 12 * n ^ 4) +
      2 * M ^ 2 * m ^ 10 * D ^ 10 / (c ^ 8 * n ^ 4) := by
  intro D m
  have D1 : 1 ≤ D := logSize_ge_one n p
  have Dp : 0 < D := by linarith
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have sn : √(n:ℝ) ^ 2 = n := Real.sq_sqrt np.le
  have sD : √D ^ 2 = D := Real.sq_sqrt Dp.le
  have hsn : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
  have hsD : 0 < √D := Real.sqrt_pos.mpr Dp
  have e1 : (n:ℝ) * (M / (c * √(n:ℝ) / √D) ^ 6) = M * D ^ 3 / (c ^ 6 * n ^ 2) := by
    rw [show (c * √(n:ℝ) / √D) ^ 6 = c ^ 6 * (√(n:ℝ) ^ 2) ^ 3 / (√D ^ 2) ^ 3 by ring, sn, sD]
    field_simp; ring
  have t2 : ((n:ℝ) * ((n - 1 : ℕ) : ℝ) / 2) * (M / (c * √(n:ℝ) / (m * √D)) ^ 6) ^ 2 ≤
      M ^ 2 * m ^ 12 * D ^ 6 / (2 * c ^ 12 * n ^ 4) := by
    rcases m0.lt_or_eq with mp | hm
    · have e2 : (M / (c * √(n:ℝ) / (m * √D)) ^ 6) ^ 2 = M ^ 2 * m ^ 12 * D ^ 6 / (c ^ 12 * n ^ 6) := by
        rw [show (c * √(n:ℝ) / (m * √D)) ^ 6 = c ^ 6 * (√(n:ℝ) ^ 2) ^ 3 / (m ^ 6 * (√D ^ 2) ^ 3) by ring, sn, sD]
        field_simp; ring
      have nn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have n0 : (0:ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have : ((n:ℝ) * ((n - 1 : ℕ) : ℝ) / 2) ≤ (n:ℝ) ^ 2 / 2 := by nlinarith
      rw [e2]
      calc _ ≤ (n:ℝ) ^ 2 / 2 * (M ^ 2 * m ^ 12 * D ^ 6 / (c ^ 12 * n ^ 6)) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by field_simp; ring
    · rw [← hm]; simp only [zero_mul, div_zero, zero_pow (by norm_num : (6:ℕ) ≠ 0), mul_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have t3 : 2 * (M / (c * √(n:ℝ) / (m * D)) ^ 4) ^ 2 / (1 / (m * D)) ^ 2 ≤
      2 * M ^ 2 * m ^ 10 * D ^ 10 / (c ^ 8 * n ^ 4) := by
    rcases m0.lt_or_eq with mp | hm
    · rw [show (c * √(n:ℝ) / (m * D)) ^ 4 = c ^ 4 * (√(n:ℝ) ^ 2) ^ 2 / (m * D) ^ 4 by ring, sn]
      apply le_of_eq; field_simp; ring
    · rw [← hm]; simp only [zero_mul, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      positivity
  unfold price6
  simp only [] at t2 t3 e1 ⊢
  linarith

end OrdinaryWildThreeHalves
end
