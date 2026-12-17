import RatioSelection
import ProjectedEnvelope
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments
open SelfNormalized.EndpointVariance SelfNormalized.RowCoefficient SelfNormalized.GaussianSymbols
open SelfNormalized.OperatorCylinder SelfNormalized.ProjectedSandwich SelfNormalized.ShiftedInversion
open SelfNormalized.PopulationAssembly SelfNormalized.CapFourier SelfNormalized.WildFourier

/-- The common signed polynomial is insensitive to endpoint atoms because
each of its ordered Gaussian derivatives is absolutely continuous. -/
theorem tested_mixed_closed {k} (Q:RowLaw k) (τ:ℝ) (n m:ℕ)
    (A V:Matrix (Fin k) (Fin k) ℝ) (vi:V*(A*A.transpose)=1) {l:ℝ} (lp:0<l)
    (lo:∀x:Vec k,l*qsize x≤GaussianOrthant.bil V x x) (s:Fin k→Bool) (t:Vec k) :
    testedQm Q τ n m A (event s t)=testedQm Q τ n m A (faceSet Finset.univ (1:Vec k) t) := by
  let closed:=faceSet Finset.univ (1:Vec k) t
  have ec:closed=GaussianOrthant.orthant t:=by ext x;simp [closed,faceSet,GaussianOrthant.orthant]
  have cm:MeasurableSet closed:=by
    rw [ec];simp only [GaussianOrthant.orthant,Set.setOf_forall]
    exact MeasurableSet.iInter (fun i=>measurableSet_le measurable_const (measurable_pi_apply i))
  unfold testedQm;congr 1;funext w;congr 1
  obtain ⟨f,_,_,law⟩:=gaussian_word_density A V vi l lp lo w
  rw [law (event s t) (eventMeas ..),law closed cm,ec]
  exact GaussianOrthant.mixed_density_integral t s _

/-- Translate the projected Fourier error to the literal ratio event and
the signed Q_m over the original, oriented cylinder, including arbitrary
endpoint choices. The ambient law and truncation scale are preserved. -/
theorem selected_error_transfer {p k n m:ℕ} (P:RowLaw p) (std:standardRows P)
    (hn:0<n) (I:Finset (Fin p)) (e:Fin k↪Fin p) (mem:∀i,e i∈I) (sg t:Vec k)
    (signs:∀i,sg i*sg i=1) (strict:Fin k→Bool) (τ b:ℝ) (bp:0<b) (b4:b≤1/4)
    (χ:ℝ→ℝ) (mχ:Measurable χ) (χb:∀y,|χ y|≤1) (off:∀y,y∉Set.Icc (-2:ℝ) 2→χ y=0)
    (A:Matrix (Fin p) (Fin p) ℝ) (F V:Matrix (Fin k) (Fin k) ℝ)
    (ff:rowFactor A e sg*(rowFactor A e sg).transpose=F*F.transpose) (vi:V*(F*F.transpose)=1) {l:ℝ} (lp:0<l)
    (lo:∀x:Vec k,l*qsize x≤GaussianOrthant.bil V x x) {δ:ℝ} :
    let S:=event strict t
    let B:=selectOriented e sg ⁻¹' S
    let N:=loadingN e sg (sqrt n)⁻¹
    let Q:=loadingS e (sqrt n)⁻¹
    let cs:=loadedMomentTerms P I N Q n m τ
    let μ:=(rowArray n P).map (sampleCap I N (affineLoads Q t) Q t τ b χ)
    let closed:=faceSet Finset.univ (1:Vec k) t
    |μ.real S - (cs.map (fun z=>z.1*evalWord (gaussianBoundary F closed) z.2 0)).sum| ≤ δ*gaussianBoundary F S 0 →
    |(rowArray n P).real {x | modifiedStatistic τ (physCap χ b) x∈B}-testedQm P τ n m A B| ≤ δ*gaussianBoundary A B 0 :=by
  intro S B N Q cs μ closed h
  have ms:MeasurableSet S:=eventMeas ..
  have num:=load_selected_N e sg (sqrt n)⁻¹
  have sc:=load_selected_Q e (sqrt n)⁻¹
  have eqC:cs=iidMomentTerms (lowerLaw P e sg) τ n m:=by
    dsimp only [cs,N,Q];rw [num,sc];exact physicalSelectedWords P e sg signs I mem n m τ
  have eqQ: (cs.map (fun z=>z.1*evalWord (gaussianBoundary F closed) z.2 0)).sum=testedQm P τ n m A B := by
    rw [eqC,testedQmLower P A F e sg signs ff τ n m S ms,tested_mixed_closed _ _ _ _ _ _ vi lp lo]
    exact iid_terms_at_face _ (standardLower P e sg signs std) τ n m F V vi lp lo _ _ _ (by simp)
  have eqS: μ.real S=(rowArray n P).real {x | modifiedStatistic τ (physCap χ b) x∈B}:=by
    change ((rowArray n P).map _).real S=_
    rw [map_measureReal_apply (sampleCap_meas I N _ Q t τ b χ mχ) ms]
    congr 1
    ext x
    exact ratio_selection hn I e mem sg t signs τ b bp b4 χ χb off strict x
  have g:=boundaryLower A F e sg ff S ms 0
  have z:lowerParam e sg 0=0:=by funext j;simp [lowerParam]
  rw [z] at g
  rw [eqS,eqQ,←g] at h
  exact h
end SelfNormalized.CutProjection
end
end
