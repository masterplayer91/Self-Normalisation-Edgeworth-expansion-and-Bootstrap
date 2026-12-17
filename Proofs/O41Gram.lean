import O41Basic
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology
namespace OrdinaryWildThreeHalves

-- OrdinaryWildThreeHalves.lean, lines 4873 to 4947
/-- A scalar, two-sided concentration estimate for actual iid rows. -/
theorem bounded_iid_average_tail {Ω:Type*} [MeasurableSpace Ω] (P:ProbabilityMeasure Ω)
    {n:ℕ} [NeZero n] (f:Ω→ℝ) (fm:Measurable f) {B d:ℝ}
    (bp:0<B) (fb:∀x,|f x|≤B) (dp:0<d) (db:d≤4*B) :
    (sample P n).real {x | d≤|blockAverage univ f x-(∫y,f y ∂(P:Measure Ω))|} ≤
        2*exp (-(n:ℝ)*d^2/(16*B^2)) := by
  let μ:Measure Ω:=P
  let m := ∫x,f x ∂μ
  let g := fun x=>f x-m
  let T := fun x:Fin n→Ω=>∑i,g (x i)
  let S := sample P n
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have fI := int_bdd μ fm fb
  have mabs : |m|≤B := by
    apply abs_integral_le_integral_abs.trans
    simpa using integral_mono fI.abs (integrable_const B) fb
  have cap(x) : |g x|≤2*B := (abs_sub ..).trans ((add_le_add (fb x) mabs).trans_eq (by ring))
  have zero : (∫x,g x ∂μ)=0 := by dsimp only [g,m]; rw [integral_sub fI (integrable_const _),integral_const]; simp
  have gi : Integrable g μ := fI.sub (integrable_const _)
  have gm : Measurable g := fm.sub_const _
  have mg (s:ℝ) (hs:|s| *(2*B)≤1) : (∫x,exp (s*g x) ∂μ)≤exp (4*B^2*s^2) := by
    have ei : Integrable (fun x=>exp (s*g x)) μ := int_bdd μ (measurable_const.mul gm).exp (fun x=>by
      rw [abs_of_pos (exp_pos _)]; apply exp_le_exp.mpr; exact (le_abs_self _).trans (by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (cap x) (abs_nonneg _)).trans hs))
    have mid : Integrable (fun x=>1+s*g x+4*B^2*s^2) μ := ((integrable_const _).add (gi.const_mul s)).add (integrable_const _)
    have pt(x) : exp (s*g x)≤1+s*g x+4*B^2*s^2 := by
      have a : |s*g x|≤1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (cap x) (abs_nonneg _)).trans hs
      have b := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le a)
      have w := pow_le_pow_left₀ (abs_nonneg _) (cap x) 2
      rw [sq_abs] at w
      nlinarith only [b,mul_le_mul_of_nonneg_left w (sq_nonneg s)]
    have h := integral_mono ei mid pt
    have jj : Integrable (fun x=>1+s*g x) μ := (integrable_const _).add (gi.const_mul s)
    rw [integral_add jj (integrable_const _),integral_add (integrable_const _) (gi.const_mul s),
      integral_const_mul,zero,mul_zero,add_zero,integral_const,integral_const] at h
    simp only [measureReal_univ_eq_one,one_smul] at h
    exact h.trans ((add_comm ..).le.trans (Real.add_one_le_exp _))
  have prod (s:ℝ) : mgf T S s=(∫y,exp (s*g y) ∂μ)^n := by
    have mass := @integral_fintype_prod_eq_pow ℝ _ Ω (Fin n) _ (fun y=>exp (s*g y)) (⟨μ⟩:MeasureSpace Ω)
      (inferInstanceAs (SigmaFinite μ))
    dsimp only [mgf,T]
    simp only [Finset.mul_sum,Real.exp_sum]
    simpa only [Fintype.card_fin] using mass
  have bd(s:ℝ) (hs:|s| *(2*B)≤1) : mgf T S s≤ exp ((n:ℝ)*(4*B^2*s^2)) := by
    rw [prod,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun _=>(exp_pos _).le) (mg s hs) _
  have int(s:ℝ) : Integrable (fun x=>exp (s*T x)) S := by
    apply mgf_pos_iff.mp
    rw [prod]
    apply pow_pos; apply integral_exp_pos
    apply int_bdd μ (measurable_const.mul gm).exp
    intro x; rw [abs_of_pos (exp_pos _)]; apply exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cap _) (abs_nonneg _))
  let s := d/(8*B^2)
  have s0 : 0<s := div_pos dp (by positivity)
  have b1 : |s| *(2*B)≤1 := by
    rw [abs_of_pos s0]; dsimp only [s]; rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<8*B^2)).2
    nlinarith only [mul_le_mul_of_nonneg_right db (by positivity : 0≤2*B)]
  have b2 : |-s| *(2*B)≤1 := by rw [abs_neg]; exact b1
  have top := (measure_ge_le_exp_mul_mgf (μ:=S) (X:=T) ((n:ℝ)*d) s0.le (int s)).trans
    (mul_le_mul_of_nonneg_left (bd s b1) (exp_nonneg _))
  have bot := (measure_le_le_exp_mul_mgf (μ:=S) (X:=T) (-(n:ℝ)*d) (neg_nonpos.mpr s0.le) (int (-s))).trans
    (mul_le_mul_of_nonneg_left (bd (-s) b2) (exp_nonneg _))
  rw [←Real.exp_add,show -s*((n:ℝ)*d)+(n:ℝ)*(4*B^2*s^2)= -(n:ℝ)*d^2/(16*B^2) by dsimp only [s];field_simp;ring] at top
  rw [←Real.exp_add,show -(-s)*(-(n:ℝ)*d)+(n:ℝ)*(4*B^2*(-s)^2)= -(n:ℝ)*d^2/(16*B^2) by dsimp only [s];field_simp;ring] at bot
  have id(x:Fin n→Ω) : blockAverage univ f x-m = T x/n := by
    dsimp only [blockAverage,T,g]; rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ np.ne']
  have incl : {x:Fin n→Ω | d≤|blockAverage univ f x-m|} ⊆ {x| (n:ℝ)*d≤T x} ∪ {x|T x≤ -(n:ℝ)*d} := by
    intro x hx; change d≤|blockAverage univ f x-m| at hx
    rw [id,abs_div,abs_of_pos np,le_div_iff₀ np] at hx
    by_cases t0:0≤T x
    · rw [abs_of_nonneg t0] at hx; exact Or.inl (by simpa [mul_comm] using hx)
    · rw [abs_of_neg (lt_of_not_ge t0)] at hx; exact Or.inr (by change T x≤_; linarith)
  exact (measureReal_mono (μ:=S) incl).trans ((measureReal_union_le _ _).trans ((add_le_add top bot).trans_eq (by ring)))

-- OrdinaryWildThreeHalves.lean, lines 15072 to 15111
def affineFeature (H:ℝ) (h:Fin 3) (x:ℝ):ℝ:=if |x|≤H then x^h.val else 0

theorem affineFeature_measurable (H:ℝ) (h:Fin 3):Measurable (affineFeature H h):=by
  unfold affineFeature;apply Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
  · fun_prop
  · exact measurable_const

theorem affineFeature_cap {H:ℝ} (ho:1≤H) (h:Fin 3) (x:ℝ):|affineFeature H h x|≤H^2:=by
  unfold affineFeature;split_ifs with b
  · rw [abs_pow];exact (pow_le_pow_left₀ (abs_nonneg x) b h.val).trans (pow_le_pow_right₀ ho (by omega))
  · rw [abs_zero];positivity

/-- A fixed-truncation moment loss for each of the three Gram entries. -/
theorem affineFeature_bias {p:ℕ} (P:ProbabilityMeasure (Vec p)) (j:Fin p) (h:Fin 3)
   {M H:ℝ} (ho:1≤H) (fi:Integrable (fun y:Vec p=>(y j)^4) (P:Measure (Vec p)))
   (fm:(∫y,(y j)^4 ∂(P:Measure (Vec p)))≤M):
   |(∫y,affineFeature H h (y j) ∂(P:Measure (Vec p)))-(∫y,(y j)^h.val ∂(P:Measure (Vec p)))|≤M/H^2:=by
  have hp:0<H:=zero_lt_one.trans_le ho
  let f:=fun y:Vec p=>affineFeature H h (y j)
  let u:=fun y:Vec p=>(y j)^h.val
  have fI:Integrable f (P:Measure (Vec p)):=int_bdd _ ((affineFeature_measurable _ _).comp (measurable_pi_apply _)) (fun y=>affineFeature_cap ho h _)
  have pt(y:Vec p):|f y-u y|≤(y j)^4/H^2:=by
    dsimp only [f,u,affineFeature];split_ifs with b
    · simp only [sub_self,abs_zero];positivity
    · rw [zero_sub,abs_neg,abs_pow]
      have ly:1≤|y j|:=ho.trans (le_of_lt (lt_of_not_ge b))
      have a:=pow_le_pow_right₀ ly (show h.val≤2 by omega)
      have d:=pow_le_pow_left₀ hp.le (le_of_lt (lt_of_not_ge b)) 2
      apply (le_div_iff₀ (pow_pos hp 2)).mpr
      convert mul_le_mul a d (sq_nonneg H) (sq_nonneg (|y j|)) using 1
      rw [sq_abs];ring
  have dif:Integrable (fun y=>f y-u y) (P:Measure (Vec p)) := (fi.div_const (H^2)).mono'
    ((affineFeature_measurable _ _ |>.comp (measurable_pi_apply _)).sub ((measurable_pi_apply _).pow_const _)).aestronglyMeasurable
    (ae_of_all _ fun y=>by rw [Real.norm_eq_abs];exact pt y)
  have uI:Integrable u (P:Measure (Vec p)):=by
    convert fI.sub dif using 1;funext x;dsimp;ring
  rw [←integral_sub fI uI]
  have fin:=integral_mono dif.abs (fi.div_const (H^2)) pt
  rw [integral_div] at fin
  exact abs_integral_le_integral_abs.trans (fin.trans (div_le_div_of_nonneg_right fm (sq_nonneg _)))

-- OrdinaryWildThreeHalves.lean, lines 15290 to 15315
/-- The union over p exponentially unlikely Gram failures costs at most
1/n when r is below the fixed Gram concentration parameter. -/
theorem exp_gram_union_budget {n p:ℕ} [NeZero n] [NeZero p] {ω:ℝ}
    (small:rate n p≤ω):
    (p:ℝ)*exp (-(n:ℝ)*ω)≤(rate n p)^2:=by
  let D:=logSize n p
  have D1:1≤D:=logSize_ge_one n p
  have dp:0≤D:=zero_le_one.trans D1
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have n1:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have r:rate n p=D*sqrt D/sqrt n:=by
    apply (sq_eq_sq₀ (div_nonneg (rpow_nonneg dp _) (sqrt_nonneg _)) (by positivity)).mp
    change (rate n p)^2=(D*sqrt D/sqrt n)^2
    rw [rate_squared,div_pow,mul_pow,sq_sqrt dp,sq_sqrt nn.le];dsimp only [D];ring
  have rnp:D≤rate n p*n:=by
    rw [r];have a:=le_mul_of_one_le_right dp (show 1≤sqrt D by simpa only [sqrt_one] using sqrt_le_sqrt D1)
    have b:=le_mul_of_one_le_right (mul_nonneg dp (sqrt_nonneg D)) (show 1≤sqrt (n:ℝ) by simpa only [sqrt_one] using sqrt_le_sqrt n1)
    apply (a.trans b).trans_eq
    field_simp;rw [mul_assoc (D*sqrt D),←sq,sq_sqrt nn.le]
  have e:(p:ℝ)*exp (-(n:ℝ)*ω)≤1/n:=by
    apply (le_div_iff₀ nn).mpr
    calc (p:ℝ)*exp (-(n:ℝ)*ω)*(n:ℝ)=exp (log p+log n-(n:ℝ)*ω):=by
          rw [Real.exp_sub,Real.exp_add,Real.exp_log pp,Real.exp_log nn,neg_mul,Real.exp_neg];ring
         _≤1:=Real.exp_le_one_iff.mpr (by dsimp [D,logSize] at rnp;linarith only [rnp,mul_le_mul_of_nonneg_right small nn.le])
  rw [rate_squared];exact e.trans (div_le_div_of_nonneg_right (one_le_pow₀ D1) nn.le)
end OrdinaryWildThreeHalves
end
