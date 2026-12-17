import RawTrialCoordinate
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification ShiftedInversion
open PolynomialBandShift (Frame)
open ProjectedSandwich (event factorLaw)

def trialAffineSet {Ω:Type*}{p n k:ℕ}(h t:ℝ)(X:Ω→V p)(ι:Fin k↪Fin p)(e:V k):Set (Fin n→Ω):=
  {x|∀i:Fin k,x∈affineFaceSet h (e i) t (fun y=>X y (ι i))}

theorem model_paired_indices (p k:ℕ)(kp:k≤p){B M U b ρ κ K T:ℝ}
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(tp:0≤T)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β→∀(ι:Fin k↪Fin p)(e:V k)(t:ℝ),(∀i,|e i|=1)→0≤t→t≤T→
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi fun _:Fin n=>μ
    |(P.real (trialAffineSet h t X ι e)+P.real (trialAffineSet h t X ι (-e)))/2-
     ((factorLaw A).map (fun x i=>e i*x (ι i))).real (event (fun _=>true) (fun _=>t))|≤C*β:=by
  obtain ⟨C,cp,rate⟩:=physical_subface_fourier p k tp Bp mp up bp r0 r1 (K:=K) κp
  refine ⟨C,cp,?_⟩
  filter_upwards [rate,eventually_ge_atTop 1] with n est n1
  intro Ω _ μ _ X r A q F β m ι e t sg tn tT h P
  let L:=fun i:Fin k=>trialDiag (ι i) t
  let S:CubeDensityChart.Entries p:=A*A.transpose
  let row:=fun (s:ℝ) x i=>s*e i*X x (ι i)-h*L i (marker X S x)
  have band(t:V q):t∈PolynomialBandShift.band b (2*maxFreq n k)→t∈PolynomialBandShift.band b (2*maxFreq n p):=by
    intro hv;refine ⟨hv.1,hv.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
    unfold maxFreq
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast n1:1≤(n:ℝ));have nk:(k:ℝ)≤p:=by exact_mod_cast kp
    linarith only [nk]
  have eps:=est μ X m.xm r m.rm A ι e L F sg (fun i=>(diag_norm (ι i) t).trans (by simpa [abs_of_nonneg tn] using tT)) m.entries
    m.fourth m.centered m.gram m.diag m.spectrum m.envelope m.positive m.second m.kurtosis (fun v hv=>m.window v (band v hv))
    (fun _=>true) (fun _=>t) (sum_nonneg fun _ _=>tn)
  let E:=event (k:=k) (fun _=>true) (fun _=>t)
  have em:MeasurableSet E:=by
    change MeasurableSet {x:V k|∀i,t<x i};simp only [setOf_forall];exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const (measurable_pi_apply i))
  have re(s:ℝ)(x i):row s x i=trialRow h (s*e i) t (fun y=>X y (ι i)) x:=by
    dsimp [row,L,trialRow];rw [trial_diag_mark X S (ι i) t (m.diag _)];ring
  have rm(s:ℝ):Measurable (row s):=by
    apply measurable_pi_lambda;intro i;simp_rw [re];change Measurable (fun x=>s*e i*X x (ι i)-h*(t/2)*(X x (ι i)^2-1));have xi:=((measurable_pi_apply (ι i)).comp m.xm);fun_prop
  have pe(s:ℝ):(transformedLaw (n:=n) μ (row s)).real E=P.real (trialAffineSet h t X ι (fun i=>s*e i)):=by
    unfold transformedLaw;rw [map_measureReal_apply (normalizedSum_measurable _ (rm s)) em]
    congr 1;ext x
    change (∀i,t<normalizedSum (row s) x i) ↔ ∀i,t<sumN h (trialRow h (s*e i) t (fun y=>X y (ι i))) x
    apply forall_congr';intro i;unfold normalizedSum sumN;simp_rw [re];rw [div_eq_inv_mul]
  change |((transformedLaw (n:=n) μ (row 1)).real E+(transformedLaw (n:=n) μ (row (-1))).real E)/2-_|≤_ at eps
  rw [pe,pe] at eps
  simpa only [one_mul,neg_one_mul,Pi.neg_def,E] using eps
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.model_paired_indices
