import SelfNormalized.Section819MaskDirection
import SelfNormalized.Section819CubicNorm

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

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
    fitCubic v v v w=fitLinear v w^3-3*energy v*fitLinear v w:=by
  have a(i j l:Fin p):v i*v j*v l*fitHerm (fitIndex i + fitIndex j + fitIndex l) w=
      v i*w i*(v j*w j*(v l*w l))-
      (if i=j then v i^2*(v l*w l) else 0)-
      (if i=l then v i^2*(v j*w j) else 0)-
      (if j=l then v j^2*(v i*w i) else 0):=by
    rw [herm_three_real]
    split_ifs <;> subst_vars <;>ring
  simp only [fitCubic,a,sum_sub_distrib,sum_ite_irrel,sum_const_zero,sum_ite_eq,Finset.mem_univ,if_true,
    ←mul_sum,←sum_mul,fitLinear,herm_one_real,energy]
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

theorem cubic_mean (v:Vec p) (hq:1≤q) (hb:0≤b)
    (E:Set (Vec p)) (hp:0<(fitStd p).real E) (en:energy v≤L)
    (he:q^2*L/2-q*b≤log ((fitStd p).real E)):
    |∫w in E,fitCubic v v v w ∂fitStd p| ≤
    (8*b^3+432+3*L*(1+(4*b^2+32)))*(fitStd p).real E:=by
  have ee:q^2*energy v/2-q*b≤log ((fitStd p).real E):=(by gcongr : _ ≤ q^2*L/2-q*b).trans he
  have aux (r:ℝ) (sq:r^2=q^2):
      (∫w in E,exp (r*fitLinear v w-q*b) ∂fitStd p)≤(fitStd p).real E:=by
    obtain ⟨ii,eh⟩:=mask_mgf v r (q*b)
    refine (setIntegral_le_integral ii (Eventually.of_forall (fun _=>exp_nonneg _))).trans ?_
    rw [eh,sq]
    exact (exp_le_exp.mpr ee).trans_eq (exp_log hp)
  have ip:=(mask_mgf v q (q*b)).1.integrableOn (s:=E)
  have im:=(mask_mgf v (-q) (q*b)).1.integrableOn (s:=E)
  have i0:IntegrableOn (fun _:Vec p=>8*b^3) E (fitStd p):=integrable_const _
  have i1:IntegrableOn (fun _:Vec p=>(1:ℝ)) E (fitStd p):=integrable_const _
  have i2:=(fit_linear_l2 v).intg.integrableOn (s:=E)
  have nn:=e_non v
  have a(w:Vec p): |fitCubic v v v w|≤8*b^3+216*(exp (q*fitLinear v w-q*b)+exp (-q*fitLinear v w-q*b))+
      3*L*(1+fitLinear v w^2):=by
    rw [cubic_real]
    refine (abs_sub ..).trans (add_le_add (by rw [abs_pow];exact cube_point hq hb _) ?_)
    rw [abs_mul,abs_of_nonneg (by positivity:0≤3*energy v)]
    exact mul_le_mul (by gcongr) (abs_le.mpr ⟨by nlinarith [sq_nonneg (fitLinear v w+1/2)],
      by nlinarith [sq_nonneg (fitLinear v w-1/2)]⟩) (abs_nonneg _) (by linarith)
  have w:=integral_mono (μ:=(fitStd p).restrict E)
    (((fit_cubic_mem v v v).integrable (by norm_num)).abs.integrableOn)
    ((i0.add ((ip.add im).const_mul 216)).add ((i1.add i2).const_mul (3*L))) a
  erw [integral_add (i0.add ((ip.add im).const_mul 216)) ((i1.add i2).const_mul (3*L)),
    integral_add i0 ((ip.add im).const_mul 216),setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_add ip im,integral_const_mul, integral_add i1 i2,setIntegral_const,smul_eq_mul] at w
  refine abs_integral_le_integral_abs.trans ?_
  linarith only [aux q rfl,aux (-q) (neg_sq _),w,
    mul_le_mul_of_nonneg_left (mask_sq_mean v hq hb E hp ee) (nn.trans en)]

end OrdinaryWildThreeHalves.EvenFit.One
