import SelfNormalized.Section838Dual
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
theorem herm_one_real (i:Fin p) (w:Vec p):
    fitHerm (fitIndex i) w=w i:=by
  rw [fitHerm,prod_eq_single i]
  · simp [fitIndex,he]
  · intro j _ hji; simp [fitIndex,hji,he]
  · simp

theorem herm_two_real (i j:Fin p) (w:Vec p):
    fitHerm (fitIndex i + fitIndex j) w=w i*w j - if i=j then 1 else 0:=by
  by_cases eq:i=j
  · subst j
    rw [fitHerm,prod_eq_single i]
    · simp [fitIndex,he,pow_two]
    · intro j _ hji; simp [fitIndex,hji,he]
    · simp
  · rw [if_neg eq,sub_zero,←herm_one_real i w,←herm_one_real j w]
    unfold fitHerm
    rw [←prod_mul_distrib]
    apply prod_congr rfl;intro a _
    by_cases h:a=i
    · subst a; simp [fitIndex,eq,he]
    · simp [fitIndex,h,he]

theorem linear_sq (v : Vec p) : Integrable (fun z => fitLinear v z ^ 2) (fitStd p) := by
  have u : MemLp (fitLinear v) 2 (fitStd p) :=
    memLp_finset_sum _ (fun i _ => (fit_hermite_mem (fitIndex i)).const_mul (v i))
  exact (memLp_two_iff_integrable_sq u.aestronglyMeasurable).mp u

theorem mask_mgf (v : Vec p) (q b : ℝ) :
    Integrable (fun w=>exp (q*fitLinear v w-b)) (fitStd p) ∧
    (∫ w,exp (q*fitLinear v w-b) ∂fitStd p)=exp (q^2*OrdinaryWildThreeHalves.energy v/2-b):=by
  let μ := gaussianReal 0 1
  have mg (t:ℝ) : (∫ x,exp (t*x) ∂μ) = exp (t^2/2) := by
    change mgf id μ t = _
    simpa only [zero_mul,zero_add,NNReal.coe_one,one_mul] using
      mgf_gaussianReal (μ:=0) (v:=1) (X:=id) (p:=μ) (by simp [μ]) t
  let f := fun i x => exp (q*v i*x)
  have eq : (fun w => exp (q*fitLinear v w-b)) =
      fun w => (∏ i,f i (w i))/exp b := by
    funext w
    simp only [Real.exp_sub,f,←Real.exp_sum,fitLinear,herm_one_real,mul_sum,mul_assoc]
  rw [eq]
  refine ⟨Integrable.div_const (@Integrable.fintype_prod ℝ _ (Fin p) _ ℝ f ⟨μ⟩
    (inferInstanceAs (SigmaFinite μ)) (fun i => gauss_exp_integrable _)) _,?_⟩
  rw [integral_div,Real.exp_sub]
  have e : (∫ w, ∏ i,f i (w i) ∂(Measure.pi fun _ : Fin p => μ)) =
      ∏ i,∫ x, f i x ∂μ := @integral_fintype_prod_eq_prod ℝ _ (Fin p) _ (fun _=>ℝ) f (fun _ => ⟨μ⟩)
    (fun _=>inferInstanceAs (SigmaFinite μ))
  change (∫ w, ∏ i,f i (w i) ∂(Measure.pi fun _ : Fin p => μ)) / _ = _
  rw [e]
  simp only [f,mg,←Real.exp_sum,mul_pow,OrdinaryWildThreeHalves.energy,mul_sum,sum_div]
theorem mask_sq_point {q v:ℝ} (hq:1≤q) (hv:0≤v) (x:ℝ):
    x^2 ≤ 4*v^2 + 16*(exp (q*x-q*v)+exp (-q*x-q*v)):=by
  have aux (a:ℝ)(ha:2*v≤a):a^2≤16*exp (q*a-q*v):=by
    have g:=exp_le_exp.mpr (show a/4+a/4≤q*a-q*v by nlinarith)
    rw [exp_add] at g
    have l:=add_one_le_exp (a/4)
    nlinarith [exp_pos (a/4),sq_nonneg (exp (a/4)-a/4)]
  rcases le_total (2*v) x with h|h
  · linarith [aux x h,sq_nonneg v,exp_pos (-q*x-q*v)]
  rcases le_total (2*v) (-x) with u|u
  · have g:=aux (-x) u
    rw [neg_sq,mul_neg,←neg_mul] at g
    linarith [sq_nonneg v,exp_pos (q*x-q*v)]
  nlinarith [mul_nonneg (show 0≤2*v-x by linarith) (show 0≤2*v+x by linarith),
    exp_pos (-q*x-q*v),exp_pos (q*x-q*v)]

#print axioms mask_mgf

theorem mask_sq_mean (v:Vec p) {q b:ℝ} (hq:1≤q) (hb:0≤b)
    (E:Set (Vec p)) {μ : ℝ} (hp : 0 < μ) (hm : (fitStd p).real E ≤ μ)
    (he:q^2*OrdinaryWildThreeHalves.energy v/2-q*b≤log μ):
    (∫ w in E,fitLinear v w ^ 2 ∂fitStd p) ≤
    (4*b^2+32)*μ:=by
  have aux (r:ℝ) (sq:r^2=q^2):
      (∫w in E,exp (r*fitLinear v w-q*b) ∂fitStd p)≤μ:=by
    obtain ⟨ii,ee⟩:=mask_mgf v r (q*b)
    refine (setIntegral_le_integral ii (Eventually.of_forall (fun _=>exp_nonneg _))).trans ?_
    rw [ee,sq]
    exact (exp_le_exp.mpr he).trans_eq (exp_log hp)
  have ip:=(mask_mgf v q (q*b)).1.integrableOn (s:=E)
  have im:=(mask_mgf v (-q) (q*b)).1.integrableOn (s:=E)
  have i0:IntegrableOn (fun _:Vec p=>4*b^2) E (fitStd p):=integrable_const _
  have w:=integral_mono (μ:=(fitStd p).restrict E) (linear_sq v).integrableOn
    (i0.add ((ip.add im).const_mul 16)) (fun w=>mask_sq_point hq hb (fitLinear v w))
  erw [integral_add i0 ((ip.add im).const_mul 16),setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_add ip im] at w
  linarith only [aux q rfl,aux (-q) (neg_sq _),w,mul_le_mul_of_nonneg_right hm (sq_nonneg b)]

theorem mask_dot (v z:Vec p) (w:Vec p):
    fitQuadratic v z w = fitLinear v w * fitLinear z w - ∑i,v i * z i:=by
  simp only [fitQuadratic,fitLinear,herm_one_real,herm_two_real,mul_sub,mul_ite,mul_one,
    mul_zero,sum_sub_distrib,sum_ite_eq,Finset.mem_univ,if_true]
  rw [sum_mul]
  simp only [mul_sum]
  congr 1
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

theorem mask_quad_abs {v z:Vec p} (hv:OrdinaryWildThreeHalves.energy v≤L) (hz:OrdinaryWildThreeHalves.energy z≤L) (w:Vec p):
    |fitQuadratic v z w|≤fitLinear v w^2 + fitLinear z w^2 + L:=by
  have a:|∑i,v i * z i|≤L:=by
    apply (abs_sum_le_sum_abs ..).trans
    have h:∑i,|v i*z i|≤∑i,(v i^2 + z i^2)/2:=by
      apply sum_le_sum;intro i _
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v i+z i)],by nlinarith [sq_nonneg (v i-z i)]⟩
    rw [←sum_div,sum_add_distrib] at h
    unfold OrdinaryWildThreeHalves.energy at hv hz
    linarith
  rw [mask_dot]
  refine (abs_sub _ _).trans (add_le_add ?_ a)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (fitLinear v w+fitLinear z w)],
    by nlinarith [sq_nonneg (fitLinear v w-fitLinear z w)]⟩

theorem herm_three_real (i j l:Fin p) (w:Vec p):
    fitHerm (fitIndex i + fitIndex j + fitIndex l) w=
    w i*w j*w l - (if i=j then w l else 0) - (if i=l then w j else 0) -
    (if j=l then w i else 0):=by
  have diff (i j l:Fin p) (il:i≠l) (jl:j≠l):
      fitHerm (fitIndex i + fitIndex j + fitIndex l) w=
      fitHerm (fitIndex i + fitIndex j) w*fitHerm (fitIndex l) w:=by
    unfold fitHerm
    rw [←prod_mul_distrib]
    apply prod_congr rfl;intro a _
    by_cases h:a=l
    · subst a;simp [fitIndex,Ne.symm il,Ne.symm jl,he]
    · simp [fitIndex,h,he]
  by_cases il:i=l
  · subst l
    by_cases ij:i=j
    · subst j
      rw [fitHerm,prod_eq_single i]
      · simp [fitIndex,he];ring
      · intro j _ hji;simp [fitIndex,hji,he]
      · simp
    · rw [add_right_comm,diff i i j ij ij,herm_two_real,herm_one_real]
      simp [ij,Ne.symm ij];ring
  by_cases jl:j=l
  · subst l
    rw [add_comm (fitIndex i) (fitIndex j),add_right_comm,diff j j i (Ne.symm il) (Ne.symm il),
      herm_two_real,herm_one_real]
    simp [il];ring
  rw [diff i j l il jl,herm_two_real,herm_one_real,if_neg il,if_neg jl]
  split <;>ring

theorem cubic_real (v:Vec p) (w:Vec p):
    fitCubic v v v w=fitLinear v w^3-3*OrdinaryWildThreeHalves.energy v*fitLinear v w:=by
  have a(i j l:Fin p):v i*v j*v l*fitHerm (fitIndex i + fitIndex j + fitIndex l) w=
      v i*w i*(v j*w j*(v l*w l))-
      (if i=j then v i^2*(v l*w l) else 0)-
      (if i=l then v i^2*(v j*w j) else 0)-
      (if j=l then v j^2*(v i*w i) else 0):=by
    rw [herm_three_real]
    split_ifs <;> subst_vars <;>ring
  simp only [fitCubic,a,sum_sub_distrib,sum_ite_irrel,sum_const_zero,sum_ite_eq,Finset.mem_univ,if_true,
    ←mul_sum,←sum_mul,fitLinear,herm_one_real,OrdinaryWildThreeHalves.energy]
  ring

theorem cube_point (hq:1≤q) (hb:0≤b) (x:ℝ):
    |x|^3 ≤ 8*b^3 + 216*(exp (q*x-q*b)+exp (-q*x-q*b)):=by
  have aux (a:ℝ)(ha:2*b≤a):a^3≤216*exp (q*a-q*b):=by
    have f:=pow_le_pow_left₀ (by linarith : 0≤a/6)
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (a/6))) 3
    rw [←exp_nat_mul] at f
    have g:=f.trans (exp_le_exp.mpr (show (↑(3:ℕ):ℝ)*(a/6)≤q*a-q*b by push_cast;nlinarith))
    linarith only [g]
  rcases le_total (2*b) x with h|h
  · rw [abs_of_nonneg (by linarith)]
    linarith [aux x h,pow_nonneg hb 3,exp_pos (-q*x-q*b)]
  rcases le_total (2*b) (-x) with u|u
  · rw [abs_of_nonpos (by linarith)]
    have g:=aux (-x) u
    rw [mul_neg,←neg_mul] at g
    linarith [pow_nonneg hb 3,exp_pos (q*x-q*b)]
  linarith only [pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith,h⟩) 3,
    exp_pos (-q*x-q*b),exp_pos (q*x-q*b)]


#print axioms mask_sq_mean
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
