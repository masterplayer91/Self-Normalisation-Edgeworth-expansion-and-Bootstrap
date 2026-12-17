import SelfNormalized.Section838Translate
import SelfNormalized.Section838Error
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
variable {v:Vec p} {E:Set (Vec p)} {μ:ℝ}
theorem charge_mean (hp:0<μ) (hm:(fitStd p).real E ≤ μ)
    (he:q^2*OrdinaryWildThreeHalves.energy v/2-q*b ≤ log μ) :
    IntegrableOn (fun w=>surcharge q b (fitLinear v w)) E (fitStd p) ∧
    (∫ w in E,surcharge q b (fitLinear v w) ∂fitStd p) ≤ 3*μ:=by
  have aux (r:ℝ) (sq:r^2=q^2):
      (∫w in E,exp (r*fitLinear v w-q*b) ∂fitStd p)≤μ:=by
    obtain ⟨ii,eh⟩:=mask_mgf v r (q*b)
    refine (setIntegral_le_integral ii (Eventually.of_forall (fun _=>exp_nonneg _))).trans ?_
    rw [eh,sq]
    exact (exp_le_exp.mpr he).trans_eq (exp_log hp)
  have ip:=(mask_mgf v q (q*b)).1.integrableOn (s:=E)
  have im:=(mask_mgf v (-q) (q*b)).1.integrableOn (s:=E)
  have i:IntegrableOn (fun _:Vec p=>(1:ℝ)) E (fitStd p):=integrable_const _
  refine ⟨i.add (ip.add im),?_⟩
  unfold surcharge
  erw [integral_add i (ip.add im),integral_add ip im,setIntegral_const,smul_eq_mul]
  linarith only [hm,aux q rfl,aux (-q) (neg_sq _)]

theorem local_error (hp:0<μ) (hm:(fitStd p).real E ≤ μ) (t:ℝ)
    (he:q^2*OrdinaryWildThreeHalves.energy v/2-q*b ≤ log μ)
    (hq:1≤q) (bb:4≤b) (eb:OrdinaryWildThreeHalves.energy v≤b^2):
    |(∫ w in E,likelihoodAt v t w ∂fitStd p) -
      ((fitStd p).real E + t*(∫ w in E,fitLinear v w ∂fitStd p))| ≤
    100*(t*b)^2*(3*μ+(∫ w in E,likelihoodAt v t w ∂fitStd p)):=by
  obtain ⟨i,c⟩:=charge_mean hp hm he
  have l:IntegrableOn (likelihoodAt v t) E (fitStd p):=
    (mask_mgf v t (t^2*OrdinaryWildThreeHalves.energy v/2)).1.integrableOn
  have u:IntegrableOn (fun _:Vec p=>(1:ℝ)) E (fitStd p):=integrable_const _
  have m:= (lin_int v E).const_mul t
  have le:=integral_mono (μ:=(fitStd p).restrict E) ((l.sub (u.add m)).abs)
    ((i.add l).const_mul (100*(t*b)^2)) (fun w=>point_error hq bb (fitLinear v w) (e_non v) eb t)
  have a:=abs_integral_le_integral_abs.trans le
  erw [integral_sub l (u.add m),integral_add u m,setIntegral_const,smul_eq_mul,mul_one,
       integral_const_mul,integral_const_mul,integral_add i l] at a
  exact a.trans (mul_le_mul_of_nonneg_left (add_le_add c le_rfl) (by positivity))
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
