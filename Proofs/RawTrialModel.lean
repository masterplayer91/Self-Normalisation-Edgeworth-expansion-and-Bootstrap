import CubeSubsetEnumeration
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments CubeDensityChart ShiftedInversion EmpiricalFrequency
open PolynomialBandShift (Frame features)

def trialDiag {p}(j:Fin p)(t:ℝ):FaceSpace p→L[ℝ]ℝ:= (t/2) •
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>ℝ) j).comp
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>Vec p) j).comp
      (ContinuousLinearMap.fst ℝ (Entries p) (Vec p×ℝ))))

theorem diag_norm {p}(j:Fin p)(t:ℝ):‖trialDiag j t‖≤|t|:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _);intro x
  change ‖(t/2)*x.1 j j‖≤_
  rw [norm_mul,Real.norm_eq_abs (t/2),abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
  have val:=((norm_le_pi_norm (x.1 j) j).trans ((norm_le_pi_norm x.1 j).trans (norm_fst_le x)))
  apply mul_le_mul _ val (norm_nonneg _) (abs_nonneg _)
  linarith only [abs_nonneg t]

theorem trial_diag_mark {Ω p}(X:Ω→V p)(S:Entries p)(j:Fin p)(t:ℝ)(diag:S j j=1)(x:Ω):
    trialDiag j t (marker X S x)=(t/2)*(X x j^2-1):=by
  change (t/2)*unpackMat (markRows X S x) j j=_
  simp [unpackMat,markRows,diag,pow_two]

def maxFreq (n p:ℕ):ℝ:=(n:ℝ)^(11+5*(p:ℝ))

structure RawTrialModel {Ω:Type*}[MeasurableSpace Ω]{p q n:ℕ}
    (μ:Measure Ω)(X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ)(F:Frame p q 2)
    (B M U b ρ κ K β:ℝ):Prop where
  xm:Measurable X
  rm:Measurable r
  entries:‖(fun i j=>(A*A.transpose) i j : Entries p)‖≤U
  fourth:∀j,MemLp (fun x=>X x j) 4 μ
  centered:∀j,∫x,X x j ∂μ=0
  gram:∀i j,∫x,X x i*X x j ∂μ=(A*A.transpose) i j
  diag:∀i,(A*A.transpose) i i=1
  spectrum:∀w:V p,κ*rowEnergy w≤GaussianOrthant.bil (A*A.transpose) w w ∧ GaussianOrthant.bil (A*A.transpose) w w≤K*rowEnergy w
  envelope:∀x,1≤r x ∧ (sqrt (n:ℝ))⁻¹*r x≤B ∧ ‖X x‖≤r x
  positive:(n:ℝ)⁻¹≤β
  second:(n:ℝ)*(∫x,((sqrt (n:ℝ))⁻¹*r x)^2 ∂μ)≤M
  kurtosis:(n:ℝ)*(∫x,((sqrt (n:ℝ))⁻¹*r x)^4 ∂μ)≤β
  window:∀t∈PolynomialBandShift.band b (2*maxFreq n p),
    ‖∫x,liftedPhase (fun i y=>features F i (X y)) t x ∂μ‖≤ρ

theorem interval_model_gap {Ω:Type*}[MeasurableSpace Ω]{p q n:ℕ}(μ:Measure Ω)(X:Ω→V p)(r:Ω→ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ)(F:Frame p q 2){B M U b ρ κ K β T:ℝ}
    (model:RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β)(j:Fin p){sg t:ℝ}
    (su:|sg|=1)(tu:|t|≤T)(small:(sqrt (n:ℝ))⁻¹*((p:ℝ)^2*T)≤1/2):
    ∀v:ℝ,2*b≤|v|→|v|≤maxFreq n p→
    ‖Cramer.phi μ (fun y=>v*trialRow (sqrt (n:ℝ))⁻¹ sg t (fun y=>X y j) y)‖≤ρ:=by
  let ι:Fin 1↪Fin p:=⟨fun _=>j,fun _ _ _=>Subsingleton.elim ..⟩
  let L:Fin 1→FaceSpace p→L[ℝ]ℝ:=fun _=>trialDiag j t
  let e:V 1:=fun _=>sg
  intro v vl vh
  let u:V 1:=fun _=>v
  have uv:‖u‖=|v|:=by simp [u,pi_norm_const,Real.norm_eq_abs]
  have sgap:=actual_quadratic_row_gap (h:=(sqrt (n:ℝ))⁻¹) μ F (by decide) X (A*A.transpose) ι e L ((abs_nonneg t).trans tu)
    (fun _=>(diag_norm j t).trans tu) (fun _=>su)
    (by simpa only [abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg (n:ℝ))),Nat.cast_one,mul_one] using small) model.window u
    (uv.ge.trans' vl) (by rw [uv,show 2*maxFreq n p/2=maxFreq n p by ring];exact vh)
  change ‖Cramer.phi μ (fun y=>∑l:Fin 1,u l*(e l*X y (ι l)-(sqrt (n:ℝ))⁻¹*L l (marker X (A*A.transpose) y)))‖≤ρ at sgap
  simpa only [Fin.sum_univ_one,u,e,L,ι,Function.Embedding.coeFn_mk,trial_diag_mark X _ j t (model.diag j),trialRow,mul_assoc] using sgap

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.interval_model_gap
