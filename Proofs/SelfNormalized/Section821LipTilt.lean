import SelfNormalized.Section821LipShell
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

theorem shell_like (v:Vec p) (q:ℝ) (w:Vec p):
    likelihood (fun i=>q*v i) w=exp (q*fitLinear v w - q^2*energy v/2):=by
  simp only [likelihood,WildCountSupport.ShiftedInversion.dot,fitLinear,
    herm_one_real,energy,mul_sum]
  congr 2
  · exact sum_congr rfl fun _ _=>by ring
  · congr 1;exact sum_congr rfl fun _ _=>by ring

theorem shell_like_int (h:Vec p) : Integrable (likelihood h) (fitStd p):=by
  convert (mask_mgf h 1 (1^2*energy h/2)).1 using 1
  funext w
  simpa only [one_mul] using shell_like h 1 w

def shellBound (A:Fin k→Vec p) (E:Set (Vec p)) (B m:ℝ):Prop :=
  ∀h:Vec p, (∀i,|fitFactor A h i|≤1/B) → (∫w in E,likelihood h w ∂fitStd p) ≤ m

theorem shell_zero {A:Fin k→Vec p} {E:Set (Vec p)} {m:ℝ} (bp:0<B) (he:shellBound A E B m):
    (fitStd p).real E≤m:=by
  simpa [likelihood,WildCountSupport.ShiftedInversion.dot] using
    he 0 (by intro i;simp [fitFactor,bp.le])

theorem shell_tilt (A:Matrix (Fin k) (Fin p) ℝ) (R:Matrix (Fin k) (Fin k) ℝ)
    (fac:A*A.transpose=R) (pd:R.PosDef) (kp:0<κ) (up:0<U)
    (lo:∀z,(1/U)*energy z≤bil (R⁻¹:Matrix (Fin k) (Fin k) ℝ) z z)
    (hi:∀z,bil (R⁻¹:Matrix (Fin k) (Fin k) ℝ) z z≤(1/κ)*energy z)
    (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B) (rs:r≤s) (st:s≤t) :
    let m:= exp (fitShift κ U)^k*gaussianOrthantMass (R⁻¹:Matrix (Fin k) (Fin k) ℝ) (flatCut r)
    shellBound A (shellEvent A s) B m ∧
    shellBound A (shellEvent A s \ shellEvent A t) B (shellRate k κ U B*(t-s)*m):=by
  intro m
  let H:Matrix (Fin k) (Fin k) ℝ:=R⁻¹
  have bp:0<B:=by linarith
  have lam:0≤1/B:=by positivity
  have lu:1/B≤1:=(div_le_iff₀ bp).mpr (by linarith)
  have a:shellBound A (shellEvent A s) B m:=by
    intro h hh
    have leq:{g | h+g∈shellEvent A s} ⊆ shellEvent A (r-1/B):=by
      intro g hg i
      have u:s≤fitFactor A (h+g) i:=hg i
      rw [show fitFactor A (h+g) i=fitFactor A h i+fitFactor A g i by
        simp [fitFactor,mul_add,sum_add_distrib]] at u
      change r-1/B≤fitFactor A g i
      linarith only [u,rs,(abs_le.mp (hh i)).2]
    have q:=measureReal_mono (μ:=fitStd p) leq (measure_ne_top _ _)
    refine (translated_mass h _ (shell_meas A s)).symm.le.trans (q.trans ?_)
    have eq:(fitStd p).real (shellEvent A (r-1/B))=gaussianOrthantMass H (flatCut (r-1/B)):=by
      rw [←gaussian_factor_precision A R fac pd,
        map_measureReal_apply (measurable_factor A) (WildOrthantGeometry.orthant_meas _)]
      rfl
    rw [eq]
    apply fit_shift_mass H kp up lo hi
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg lam,one_div,inv_mul_eq_div]
    exact (div_le_one bp).mpr hr
  refine ⟨a,?_⟩
  intro h hh
  have u:=a h hh
  rw [integral_diff (shell_meas A t) (shell_like_int h).integrableOn (shell_sub A st),
    shell_eq A R fac pd,shell_eq A R fac pd]
  rw [shell_eq A R fac pd] at u
  let x:=flatCut s-fitFactor A h
  have hx(i):|x i|≤B-1:= (abs_sub s _).trans (by linarith only [hh i,hs,lu])
  have e:flatCut t-fitFactor A h=x+flatCut (t-s):=by
    funext i;simp only [x,Pi.add_apply,Pi.sub_apply,flatCut];ring
  rw [e]
  have nn:=zero_le_one.trans (shell_ge k kp U hb)
  exact (shell_mass H kp up lo hi hb x hx (sub_nonneg.mpr st)).trans
    (mul_le_mul_of_nonneg_left u (mul_nonneg nn (sub_nonneg.mpr st)))

def shellVar (κ:ℝ) := 32 * exp (1/κ)
theorem shell_sq {A:Fin k→Vec p} {E:Set (Vec p)} {m:ℝ} (hb:2≤B)
    (he:shellBound A E B m) (v:Vec p) (hv:energy v≤1/κ)
    (hd:∀i,|∑j,v j*A i j|≤1):
    (∫ w in E,fitLinear v w ^ 2 ∂fitStd p) ≤ shellVar κ * B^2*m:=by
  have bp:0<B:=by linarith
  have lb:0≤1/B:=by positivity
  have lu:1/B≤1:=(div_le_iff₀ bp).mpr (by linarith)
  have a(q:ℝ) (hq:|q|=1/B):
      (∫w in E,exp (q*fitLinear v w) ∂fitStd p) ≤ exp (1/κ)*m:=by
    let h:Vec p:=fun j=>q*v j
    have hh(i):|fitFactor A h i|≤1/B:=by
      rw [show fitFactor A h i=q*(∑j,v j*A i j) by
        unfold fitFactor h;rw [mul_sum];exact sum_congr rfl fun _ _=>by ring,abs_mul,hq]
      exact mul_le_of_le_one_right lb (hd i)
    have v0:0≤energy v:=sum_nonneg fun _ _=>sq_nonneg _
    have qu:q^2≤1:=by rw [←sq_abs,hq];exact pow_le_one₀ lb lu
    have e:(fun w=>exp (q*fitLinear v w))=fun w=>exp (q^2*energy v/2)*likelihood h w:=by
      funext w
      unfold h;rw [shell_like,←exp_add];congr 1;ring
    rw [e,integral_const_mul]
    have mn:0≤m:=measureReal_nonneg.trans (shell_zero bp he)
    exact (mul_le_mul_of_nonneg_left (he h hh) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith only [hv,v0,qu])) mn)
  have ip:= (mask_mgf v (1/B) 0).1.integrableOn (s:=E)
  have im:= (mask_mgf v (-(1/B)) 0).1.integrableOn (s:=E)
  simp only [sub_zero] at ip im
  have pt(w:Vec p):fitLinear v w^2 ≤ 16*B^2*(exp (1/B*fitLinear v w)+exp (-(1/B)*fitLinear v w)):=by
    have u:=mask_sq_point (le_refl 1) (le_refl 0) (1/B*fitLinear v w)
    simp only [one_mul,neg_one_mul,sub_zero,zero_pow (by decide : 2≠0),mul_zero,zero_add] at u
    rw [neg_mul]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left u (sq_nonneg B)).trans_eq (by ring))
    exact le_of_eq (by field_simp)
  have z:=integral_mono (μ:=(fitStd p).restrict E) (fit_linear_l2 v).intg.integrableOn
    ((ip.add im).const_mul (16*B^2)) pt
  erw [integral_const_mul,integral_add ip im] at z
  refine z.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (a _ (abs_of_nonneg lb)) (a (-(1/B)) (by rw [abs_neg,abs_of_nonneg lb])))
    (by positivity)).trans_eq ?_)
  unfold shellVar;ring

end OrdinaryWildThreeHalves.EvenFit
