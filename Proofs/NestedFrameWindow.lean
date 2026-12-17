import FittedCubicParents
import RawUpperAffineCrossing
import ObservedCubicSpecialization
open MeasureTheory Real Set Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalGaussian EmpiricalCube EmpiricalEndpoint EmpiricalFrequency
open PolynomialBandShift TrueBoundedComponent

/-- Embed the complete smaller polynomial lift by zero-padding monomial
coefficients. The phase and the supremum norm are both preserved exactly. -/
theorem frame_embed_window {p j k d e:ℕ}(F:Frame p j d)(G:Frame p k e)(de:d≤e)(t:V j):
    ∃u:V k,‖u‖=‖t‖ ∧ ∀x,phase G u x=phase F t x:=by
  classical
  choose ι hι using (fun i=>G.complete (F.ex i) (F.pos i) ((F.bound i).trans de))
  have inj:Function.Injective ι:=fun i l hi=>F.inj ((hι i).symm.trans ((congrArg G.ex hi).trans (hι l)))
  let u:V k:=fun a=>∑i:Fin j,if ι i=a then t i else 0
  have agree(i):u (ι i)=t i:=by simp [u,inj.eq_iff]
  have bound(a):‖u a‖≤‖t‖:=by
    by_cases ch:∃i,ι i=a
    · obtain ⟨i,rfl⟩:=ch;rw [agree];exact norm_le_pi_norm t i
    · simp only [u,show ∀i,¬ ι i=a from fun i h=>ch ⟨i,h⟩,if_false,sum_const_zero,norm_zero,norm_nonneg]
  refine ⟨u,le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 bound) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i=>by rw [←agree i];exact norm_le_pi_norm u _)),?_⟩
  intro x
  have eq:(∑a,u a*features G a x)=∑i,t i*features F i x:=by
    dsimp only [u];simp_rw [Finset.sum_mul];rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,features,hι]
  simp only [phase,liftedPhase,eq]

theorem native_raw_trial {p q k n:ℕ}[NeZero n][NeZero p](P:RowLaw p)(G:Frame p q 3)(F:Frame p k 2)
    (X:Vec p→Vec p)(A:M p){B b ρ κ K β U:ℝ}(U2:2≤U)
    (mod:NativeInputs (n:=n) P G X A B b (U*maxFreq n p) ρ κ K β)
    (bound:‖(fun i j=>(gram A) i j:Entries p)‖≤1):
    RawTrialModel (n:=n) (P:Measure (Vec p)) X (fun x=>1+‖X x‖) A F B (2+2*(p:ℝ)) 1 b ρ κ K β:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let h:=(sqrt (n:ℝ))⁻¹
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have h2:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have boundx(j):MemLp (fun x=>X x j) 4 (P:Measure (Vec p)):=by
    apply MemLp.of_bound (((measurable_pi_apply j).comp mod.measurable).aestronglyMeasurable) (B/h)
    apply ae_of_all;intro x
    have en:1+‖X x‖≤B/h:=(le_div_iff₀ hp).mpr (by simpa only [mul_comm] using (mod.envelope x).2.1)
    exact (norm_le_pi_norm (X x) j).trans ((by linarith:‖X x‖≤1+‖X x‖).trans en)
  refine ⟨mod.measurable,measurable_const.add mod.measurable.norm,bound,boundx,mod.centered,mod.gram,mod.diag,mod.spectrum,mod.envelope,mod.beta,?_,?_,?_⟩
  · change (n:ℝ)*(∫x,(h*(1+‖X x‖))^2 ∂(P:Measure (Vec p)))≤_
    simp_rw [mul_pow];rw [integral_const_mul,←mul_assoc,h2,one_mul];exact mod.second
  · change (n:ℝ)*(∫x,(h*(1+‖X x‖))^4 ∂(P:Measure (Vec p)))≤_
    simp_rw [mul_pow];rw [integral_const_mul,←mul_assoc,show (n:ℝ)*h^4=h^2 by calc _=((n:ℝ)*h^2)*h^2:=by ring
                                                                                 _=_:=by rw [h2,one_mul]]
    exact mod.fourth
  · intro t ht;obtain ⟨u,un,matchF⟩:=frame_embed_window F G (by decide) t
    have mf:0≤maxFreq n p:=by dsimp [maxFreq];positivity
    have gu:=mod.window u ⟨un.ge.trans' ht.1,(un.le.trans ht.2).trans (mul_le_mul_of_nonneg_right U2 mf)⟩
    change ‖∫x,phase F t (X x) ∂(P:Measure (Vec p))‖≤ρ
    simpa only [matchF] using gu

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.native_raw_trial
