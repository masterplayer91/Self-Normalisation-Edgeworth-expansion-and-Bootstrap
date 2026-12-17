import BetaSamplingJet
import ActualExtremeRectangle
namespace SelfNormalized.BetaProductJet
open MeasureTheory ProbabilityTheory Set Filter Real Finset Specification PositiveScalar BetaPopulation Polynomial
open BetaSamplingJet BetaScalarCoefficient TwoTermProducts
open scoped Topology
noncomputable section
def box (p:ℕ) (x:ℝ):Set (Vec p):=univ.pi (fun _=>Iic x)
theorem box_rect (p:ℕ) (x:ℝ):isRectangle (box p x):=⟨fun _=>Iic x,fun _=>inferInstance,by ext y;exact Set.mem_univ_pi⟩
theorem upper_rect (x:ℝ):isRectangle (upper x):=by
 refine ⟨fun _=>Ioi x,fun _=>inferInstance,?_⟩
 ext y;simp [upper,Fin.forall_fin_one]
theorem mass (n p:ℕ) (x:ℝ):rectangleMass (row p) n (box p x)=(1-rectangleMass (row 1) n (upper x))^p:=by
 have U:upper x=univ.pi (fun _:Fin 1=>Ioi x):=by ext y;simp [upper,Set.mem_univ_pi,Fin.forall_fin_one]
 rw [box,original_mass _ (fun _:Fin p=>Beta23Law.scalar) rfl _ (fun _=>measurableSet_Iic),U,
   original_mass _ (fun _:Fin 1=>Beta23Law.scalar) rfl _ (fun _=>measurableSet_Ioi)]
 simp only [prod_const,card_univ,Fintype.card_fin,pow_one]
 congr 1
 unfold scalarMass
 have m:Measurable (@Student.selfRoot n):=by unfold Student.selfRoot Student.total Student.sumsq;fun_prop
 rw [←compl_Ioi (a:=x),Set.preimage_compl,measureReal_compl (m measurableSet_Ioi),measureReal_univ_eq_one]
theorem coeff_product {p s:ℕ} (pp:0<p) (sp:2≤s) (x:ℝ) (j:ℕ) (js:j<s):
 (jet p s (box p x)).coeff j = ((1-jet 1 s (upper x))^p).coeff j := by
 let A:=jet p s (box p x)
 let B:=1-jet 1 s (upper x)
 let U:=fun n=>1-rectangleMass (row 1) n (upper x)
 obtain ⟨C,hc⟩:=approx sp pp _ (box_rect p x)
 obtain ⟨D,hd⟩:=approx sp (by decide:0<1) _ (upper_rect x)
 let M:=1+|B.eval 0|
 have bm:=(((B.continuous.continuousAt.tendsto).comp small).abs).eventually_lt_const (by dsimp [M];linarith:|B.eval 0|<M)
 have pol:∀ᶠ n in atTop, |(A-B^p).eval (h n)|≤(C+ D*p*M^(p-1))*(h n)^s:=by
   filter_upwards [hc,hd,bm] with n cn dn bn
   have one:|U n-B.eval (h n)|≤D*(h n)^s:=by
     dsimp [U,B];simp only [eval_sub,eval_one,sub_sub_sub_cancel_left,abs_sub_comm];simpa [abs_sub_comm] using dn
   have un:0≤rectangleMass (row 1) n (upper x):=ENNReal.toReal_nonneg
   have uu:rectangleMass (row 1) n (upper x)≤1:=by
     letI : IsProbabilityMeasure ((row 1):Measure (Vec 1)):=(row 1).property
     letI : IsProbabilityMeasure (Measure.pi (fun _:Fin n=>((row 1):Measure (Vec 1)))):=MeasureTheory.Measure.pi.instIsProbabilityMeasure _
     unfold rectangleMass;apply measureReal_le_one
   have md:max |U n| |B.eval (h n)|≤M:=max_le (by dsimp [U,M];rw [abs_of_nonneg (by linarith)];linarith [abs_nonneg (B.eval 0)]) bn.le
   have pw:=abs_pow_sub_pow_le (U n) (B.eval (h n)) p
   have cover:|U n^p-B.eval (h n)^p|≤D*(h n)^s*p*M^(p-1):=by
     apply pw.trans;gcongr
     exact mul_nonneg ((abs_nonneg _).trans dn) (Nat.cast_nonneg _)
   rw [mass] at cn
   have tr:=abs_sub_le (A.eval (h n)) (U n^p) (B.eval (h n)^p)
   rw [abs_sub_comm (A.eval (h n)) (U n^p)] at tr
   simp only [eval_sub,eval_pow]
   change |U n^p-A.eval (h n)|≤_ at cn
   linarith only [tr,cn,cover,show D*h n^s*p*M^(p-1)+C*h n^s=(C+D*p*M^(p-1))*h n^s by ring]
 have Z:=FixedJetIdentity.unique (s-1) h pos small (A-B^p) (by simpa only [Nat.sub_add_cancel (by omega:1≤s)] using pol) j (by omega)
 exact sub_eq_zero.mp (by simpa only [coeff_sub] using Z)
end
end SelfNormalized.BetaProductJet
#print axioms SelfNormalized.BetaProductJet.coeff_product
