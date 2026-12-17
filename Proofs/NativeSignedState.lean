import NativeJointRank
import EmpiricalRankCubic
open MeasureTheory Real Finset Set Filter
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalGaussian EmpiricalEndpoint EmpiricalReservoir
open PolynomialBandShift (Frame)

theorem native_signed_state (p:ℕ){κ K η:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(flag:Bool):
    ∃H:ℝ,0<H ∧ ∀(n:ℕ)[NeZero n]{q d:ℕ}(P:RowLaw (p+1))(F:Frame (p+1) q d)
    (X:Vec (p+1)→Vec (p+1))(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ){B b U ρ β:ℝ},
    NativeInputs (n:=n) P F X A B b U ρ κ K β→∀a∈Icc η (1-η),
    let h:=(sqrt (n:ℝ))⁻¹;let μ:Measure (Vec (p+1)):=P
    let M:ℝ:=2+2*((p+1:ℕ):ℝ)
    let st:=populationFace μ X a h
    secondRow μ X=correl P ∧ gram A=Matrix.of (secondRow μ X) ∧
    thirdRow μ X=parentThird P ∧ (correl P,a)∈spectralClass (p+1) κ K η 1 ∧
    st∈faceCenters (p+1) κ K η 1 (1+M) 1 ∧
    ∀j,‖scoreGradient flag j μ X a h‖≤H:=by
  let M:ℝ:=2+2*((p+1:ℕ):ℝ)
  choose δ C δp cp work using fun j:Fin (p+1)=>corrected_taylor p (B:=1) (W:=1+M) (H:=1) kp Kp ep eu flag j
  let H:=1+∑j,C j
  have nc:0≤∑j,C j:=sum_nonneg (fun i _=>cp i)
  refine ⟨H,add_pos_of_pos_of_nonneg zero_lt_one nc,?_⟩
  intro n _ k d P F X A B b U ρ β nat a ha h μ M₀ st
  haveI:IsProbabilityMeasure μ:=P.2
  have n1:1≤(n:ℝ):=by exact_mod_cast NeZero.one_le
  have np:0<(n:ℝ):=zero_lt_one.trans_le n1
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have h1:h≤1:=by apply inv_le_one_of_one_le₀;simpa using sqrt_le_sqrt n1
  let r:=fun y=>1+‖X y‖
  have er:Integrable (fun y=>r y^2) μ:=by
    apply (integrable_const (μ:=μ) ((B/h)^2)).mono' ((measurable_const.add nat.measurable.norm).pow_const _).aestronglyMeasurable
    apply ae_of_all;intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (zero_le_one.trans (nat.envelope y).1)
    apply (le_div_iff₀ hp).2;rw [mul_comm];exact (nat.envelope y).2.1
  have sg:gram A=Matrix.of (secondRow μ X):=by ext i j;exact (nat.gram i j).symm
  have R:secondRow μ X=correl P:=by funext i j;exact (nat.gram i j).trans (congrFun (congrFun nat.factor i) j)
  have T:thirdRow μ X=parentThird P:=by
    funext i j l
    let f:=fun z:Vec (p+1)=>z i*z j*z l
    have fm:Measurable f:=by dsimp only [f];fun_prop
    have eq:=integral_map (μ:=μ) nat.measurable.aemeasurable (fm.aestronglyMeasurable (μ:=μ.map X))
    rw [nat.law] at eq
    exact eq.symm
  have sp:spectrum (Matrix.of (secondRow μ X)) κ K:=by rw [←sg];exact nat.spectrum
  have qc:=physical_rank_center μ X nat.measurable r er nat.second (fun x=>(nat.envelope x).2.2) hp.le h1 nat.centered
    (fun j=>(nat.gram j j).trans (nat.diag j)) sp ep.le ha
  have rs:(correl P,a)∈spectralClass (p+1) κ K η 1:=by
    rw [population_state X a h nat.centered] at qc
    rw [←R];exact qc.1.1
  refine ⟨R,sg,T,rs,qc,?_⟩
  intro j
  apply ((fderiv ℝ (correctedFace flag j) st).opNorm_comp_le faceLoad).trans
  calc _≤C j*1:=mul_le_mul (work j st qc).1 (faceLoad_norm _) (norm_nonneg _) (cp j)
       _≤H:=by have z:=single_le_sum (s:=univ) (f:=C) (fun i _=>cp i) (mem_univ j);dsimp only [H];linarith
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.native_signed_state
