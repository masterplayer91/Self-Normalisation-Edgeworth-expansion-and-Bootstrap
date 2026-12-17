import RawTrialModel
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification ShiftedInversion
open PolynomialBandShift (Frame)
open ProjectedSandwich (event factorLaw)

def fittedAffineFace {Ω:Type*}{p n:ℕ}(h t:ℝ)(X:Ω→V p)(S:CubeDensityChart.Entries p)
    (L:Fin p→FaceSpace p→L[ℝ]ℝ)(j:Fin p)(sg:ℝ):Set (Fin n→Ω):=
    {x|t<sumN h (fun y=>sg*X y j-h*L j (marker X S y)) x}

def fittedAffineSet {Ω:Type*}{p n k:ℕ}(h t:ℝ)(X:Ω→V p)(S:CubeDensityChart.Entries p)
    (L:Fin p→FaceSpace p→L[ℝ]ℝ)(ι:Fin k↪Fin p)(e:V k):Set (Fin n→Ω):=
    {x|∀i:Fin k,x∈fittedAffineFace h t X S L (ι i) (e i)}

theorem model_fitted_indices (p k:ℕ)(kp:k≤p){B M U b ρ κ K H:ℝ}
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(hp:0≤H)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β→∀(L:Fin p→FaceSpace p→L[ℝ]ℝ)(ι:Fin k↪Fin p)(e:V k)(t:ℝ),(∀j,‖L j‖≤H)→(∀i,|e i|=1)→0≤t→
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi fun _:Fin n=>μ
    |(P.real (fittedAffineSet h t X (A*A.transpose) L ι e)+P.real (fittedAffineSet h t X (A*A.transpose) L ι (-e)))/2-
     ((factorLaw A).map (fun x i=>e i*x (ι i))).real (event (fun _=>true) (fun _=>t))|≤C*β:=by
  obtain ⟨C,cp,rate⟩:=physical_subface_fourier p k hp Bp mp up bp r0 r1 (K:=K) κp
  refine ⟨C,cp,?_⟩
  filter_upwards [rate,eventually_ge_atTop 1] with n est n1
  intro Ω _ μ _ X r A q F β m L ι e t bound sg tn h P
  let S:CubeDensityChart.Entries p:=A*A.transpose
  let row:=fun (s:ℝ) x i=>s*e i*X x (ι i)-h*L (ι i) (marker X S x)
  have band(t:V q):t∈PolynomialBandShift.band b (2*maxFreq n k)→t∈PolynomialBandShift.band b (2*maxFreq n p):=by
    intro hv;refine ⟨hv.1,hv.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
    unfold maxFreq
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast n1:1≤(n:ℝ));have nk:(k:ℝ)≤p:=by exact_mod_cast kp
    linarith only [nk]
  have eps:=est μ X m.xm r m.rm A ι e (fun i=>L (ι i)) F sg (fun i=>bound (ι i)) m.entries
    m.fourth m.centered m.gram m.diag m.spectrum m.envelope m.positive m.second m.kurtosis (fun v hv=>m.window v (band v hv))
    (fun _=>true) (fun _=>t) (sum_nonneg fun _ _=>tn)
  let E:=event (k:=k) (fun _=>true) (fun _=>t)
  have em:MeasurableSet E:=by
    change MeasurableSet {x:V k|∀i,t<x i};simp only [setOf_forall];exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const (measurable_pi_apply i))
  have rm(s:ℝ):Measurable (row s):=by
    apply measurable_pi_lambda;intro i
    exact (measurable_const.mul ((measurable_pi_apply _).comp m.xm)).sub (measurable_const.mul ((L (ι i)).continuous.measurable.comp (marker_meas X m.xm S)))
  have pe(s:ℝ):(transformedLaw (n:=n) μ (row s)).real E=P.real (fittedAffineSet h t X (A*A.transpose) L ι (fun i=>s*e i)):=by
    unfold transformedLaw;rw [map_measureReal_apply (normalizedSum_measurable _ (rm s)) em]
    congr 1;ext x
    change (∀i,t<normalizedSum (row s) x i) ↔ ∀i,t<sumN h (fun y=>s*e i*X y (ι i)-h*L (ι i) (marker X S y)) x
    apply forall_congr';intro i;unfold normalizedSum sumN;rw [div_eq_inv_mul]
  change |((transformedLaw (n:=n) μ (row 1)).real E+(transformedLaw (n:=n) μ (row (-1))).real E)/2-_|≤_ at eps
  rw [pe,pe] at eps
  simpa only [one_mul,neg_one_mul,Pi.neg_def,E] using eps
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.model_fitted_indices
