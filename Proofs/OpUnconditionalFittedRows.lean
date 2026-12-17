import OperatorFitRegions
import ParamUnconditionalFittedRows
import ParameterSlices
import UnconditionalFittedRows
import OpMaskedFittedCompletion
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalTwoBands
variable {S:Type}[NormedAddCommGroup S][NormedSpace ℝ S]
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
theorem operator_unconditional_fitted_rows {p k d:ℕ}[NeZero k](F:Frame p k d)(K0 W:ℝ)
    (r N G:ℕ)(rp':1≤r)(gN:k+1<G){b ρ θ τ:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(tp:0<θ)(zp:0<τ)
    (g0:(EV k)×Θ→EV k)(sd:ContDiff ℝ (r+1:ℕ) g0)
    (L:ℝ≥0)(gl:LipschitzWith L g0)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)(sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (r+1:ℕ) δ):
    ∃K D:ℝ,0≤K ∧ 0≤D ∧ ∀(t:Θ)(D₀:EV k→L[ℝ](EV k)),‖D₀‖≤1→let g:=fun x:EV k=>g0 (x,t); ∀(n nobs m:ℕ)[NeZero nobs](z:Rows nobs p){eps:ℝ}(shift:V p),
      goodSample F K0 W b ((n:ℝ)^9) ρ eps z→eps≤1/2→‖shift‖≤W→
      ∀{h:ℝ},0<h→(n:ℝ)*h^2=1→θ*(n:ℝ)≤(m:ℝ)→(G:ℝ)≤m/8→m≤n→2*(sqrt k*b)≤(n:ℝ)^9→
      ∀(q:Fin N→(EV k→L[ℝ]ℝ))(v:Fin N→EV k),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀U:OperatorFrozenFit S k N D₀ δ,
      let Raw:=fun s:S=>(Measure.pi (fun _:Fin m=>indexLaw nobs)).real
        {idx|h • ∑i,rawLift F (z (idx i)+shift)∈U.region g q s}
      ∃H:S→ℝ,(∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ (∀s j,j≤r→‖iteratedFDeriv ℝ j H s‖≤K) ∧
      ∀s,|Raw s-H s|≤D/(n:ℝ)^7+exp (-(m:ℝ)/8):=by
  obtain ⟨K,D,masking⟩:=operator_masked_fitted_continuation (S:=S) F K0 W r N G rp' gN bp rp rr
    (by positivity:0<θ/8) zp g0 sd L gl M R δ M0 dp bound cut sm cert
  refine ⟨max 0 K,max 0 D,le_max_left _ _,le_max_left _ _,?_⟩
  intro tPar D₀ dn g
  have sec:=joint_section g0 sd L gl M R bound cut tPar
  have gd:=sec.1
  have lip:=sec.2.1
  intro n nobs m _ z eps shift good es sw h hp hs lo big up band q v qn vn qv U Raw
  letI : DecidableEq (Fin m):=Classical.decEq _
  let μ:=fun _:Fin m=>indexLaw nobs
  let A:=fun _:Fin m=>keptIndices K0 z
  have ms(i:Fin m):MeasurableSet (A i):=(Set.toFinite _).measurableSet
  let w:=fun t:Fin m→Bool=>(weight μ A t).toReal
  let pos:=fun t:Fin m→Bool=>(m:ℝ)/8<(countM t:ℝ)
  let G₀:=fun s:S=>{idx:Fin m→Fin nobs|h • ∑i,rawLift F (z (idx i)+shift)∈U.region g q s}
  let X:=fun t s=>(conditioned μ A t).real (G₀ s)
  letI(t:Fin m→Bool):IsProbabilityMeasure (conditioned μ A t):=Measure.pi.instIsProbabilityMeasure _
  let U':=fun (t:Fin m→Bool)(w:inactive t→Fin nobs)=>U.shift q (shift_frozen F K0 z shift t h w)
  let ν:=centeredLiftLaw F (keptRows K0 z shift)
  let Y:=fun (t:Fin m→Bool)(s:S)=> ∫w,(noised (finiteGroup (active t) ν h) (sqrt G*(τ/(n:ℝ)^8))).real
      ((U' t w).region g q s) ∂Measure.pi (fun _:inactive t=>restLaw K0 z)
  have yb(t)(ok:pos t):(∀s,0≤Y t s ∧ Y t s≤1) ∧ ContDiff ℝ r (Y t) ∧ (∀s j,j≤r→‖iteratedFDeriv ℝ j (Y t) s‖≤max 0 K) ∧
      ∀s,|X t s-Y t s|≤(max 0 D)/(n:ℝ)^7:=by
    have low:θ/8*(n:ℝ)≤(Fintype.card (active t):ℝ):=by rw [active_card];dsimp only [pos] at ok;linarith
    have ig:G≤Fintype.card (active t):=by rw [active_card];exact_mod_cast big.trans ok.le
    have iu:Fintype.card (active t)≤n:=(Fintype.card_subtype_le _).trans ((Fintype.card_fin m).le.trans up)
    have cur:=masking tPar D₀ dn n nobs m z shift good (by linarith) sw t hp hs low ig iu band q v qn vn qv (U' t)
    refine ⟨cur.1,cur.2.1,fun s j jr=>(cur.2.2.1 s j jr).trans (le_max_right _ _),?_⟩
    intro s
    have meet:{idx:Fin m→Fin nobs|h • ∑i:active t,centeredLift F (keptRows K0 z shift) (z (idx i)+shift)∈
            (U' t (fun i:inactive t=>idx i)).region g q s}=G₀ s:=by
      ext idx;change _∈(U.shift q (shift_frozen F K0 z shift t h _)).region g q s ↔ _∈U.region g q s
      rw [OperatorFrozenFit.shift_mem,unfreeze_sum]
    have e:=cur.2.2.2 s
    change |(conditioned μ A t).real _-Y t s|≤_ at e
    rw [meet] at e;exact e.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have sc:=mask_mixing w (fun _=>ENNReal.toReal_nonneg) (total_mask_mass μ A ms) pos r X Y
    (max 0 K) ((max 0 D)/(n:ℝ)^7) (le_max_left _ _) (by positivity) (fun _ _=>⟨measureReal_nonneg,measureReal_le_one⟩) yb
  have bad:∑t,(@ite ℝ (pos t) (Classical.propDecidable _) 0 (w t))≤exp (-(m:ℝ)/8):=by
    have b:=weight_count_bad μ A ms (α:=1/2) (fun i=>by change (1/2:ℝ)≤(indexLaw nobs).real (keptIndices K0 z);rw [kept_mass];linarith only [es,good.1])
    simp only [Fintype.card_fin] at b
    rw [show (1/2:ℝ)*m/4=(m:ℝ)/8 by ring,show -((1/2:ℝ)*m)/4= -(m:ℝ)/8 by ring] at b
    apply le_trans _ b;apply sum_le_sum;intro t _;by_cases z:pos t
    · have ne:=not_le.mpr z;simp [z,ne]
    · have le:=le_of_not_gt z;simp [z,le,w]
  refine ⟨_,sc.1,sc.2.1,sc.2.2.1,?_⟩
  intro s;change |(Measure.pi μ).real (G₀ s)-_|≤_
  rw [real_marked μ A ms _ (Set.toFinite _).measurableSet]
  exact (sc.2.2.2 s).trans (add_le_add_left bad _)
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.operator_unconditional_fitted_rows
