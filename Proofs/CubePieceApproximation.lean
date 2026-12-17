import ClosedCubePieces
open MeasureTheory Real Set Finset Function
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
theorem sideWeight_unit {p:ℕ}(s:Fin p→Fin 3):|sideWeight s|=1:=by
  unfold sideWeight;rw [Finset.abs_prod];apply prod_eq_one;intro i _;split <;> norm_num

theorem cube_regular_from_subfaces {p r m:ℕ}(P:Measure E)[IsProbabilityMeasure P]
    (u w:E→Fin p→ℝ)(um:Measurable u)(wm:Measurable w)(wp:∀x j,0≤w x j)
    (D H:(Fin p→Fin 3)→ℝ)
    (pieces:∀s,RegularApprox r (D s) (H s) ((step P)^[m] (indicatorTest _ (piece_measurable u w um wm s)))):
    RegularApprox r (∑s,D s) (∑s,H s) ((step P)^[m] (indicatorTest _ (positive_cube_measurable u w um wm))):=by
  classical
  choose g close smooth bd using pieces
  let F:=fun y:E=>∑s:Fin p→Fin 3,sideWeight s • (g s).value y
  have S(s:Fin p→Fin 3):ContDiff ℝ r (fun x=>sideWeight s • (g s).value x):=(smooth s).const_smul _
  have js:ContDiff ℝ r F:=ContDiff.sum (fun s _=>S s)
  have jb(j:ℕ)(jr:j≤r)(y:E):‖iteratedFDeriv ℝ j F y‖≤∑s,H s:=by
    have e:=congrFun (iteratedFDeriv_sum (u:=univ) (f:=fun (s:Fin p→Fin 3) y=>sideWeight s • (g s).value y) (fun s _=>(S s).of_le (by exact_mod_cast jr))) y
    rw [e];simp only [Finset.sum_apply];apply (norm_sum_le _ _).trans
    apply sum_le_sum;intro s _
    rw [iteratedFDeriv_const_smul_apply' ((smooth s).of_le (by exact_mod_cast jr)).contDiffAt]
    have nn:=norm_smul (sideWeight s) (iteratedFDeriv ℝ j (g s).value y)
    rw [Real.norm_eq_abs,sideWeight_unit,one_mul] at nn
    exact nn.le.trans (bd s j jr y)
  let out:Test E:={value:=F,meas:=js.continuous.measurable,bounded:=⟨∑s,H s,fun y=>by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using jb 0 (Nat.zero_le _) y⟩}
  refine ⟨out,?_,js,jb⟩
  intro y
  let A:=positiveCube u w
  let B:=fun s=>cubePiece u w s
  let T:=Measure.pi (fun _:Fin m=>P)
  let Y:=fun v:Fin m→E=>y+∑i,v i
  have ym:Measurable Y:=by dsimp [Y];fun_prop
  let fg:=fun (s:Fin p→Fin 3)(v:Fin m→E)=>sideWeight s*(B s).indicator (fun _=>(1:ℝ)) (Y v)
  have ig(s):Integrable (fg s) T:=
    (((indicatorTest (B s) (piece_measurable u w um wm s)).integrable_comp T ym).const_mul (sideWeight s))
  have base:((step P)^[m] (indicatorTest A (positive_cube_measurable u w um wm))).value y=
      ∑s,sideWeight s*((step P)^[m] (indicatorTest (B s) (piece_measurable u w um wm s))).value y:=by
    simp_rw [iid_integral];change (∫v,A.indicator (fun _=>(1:ℝ)) (Y v) ∂T)=_
    have ex(v):A.indicator (fun _=>(1:ℝ)) (Y v)=∑s,fg s v:=closed_cube_indicator_expansion u w wp (Y v)
    simp_rw [ex];rw [integral_finset_sum _ (fun i _=>ig i)]
    apply sum_congr rfl;intro s _;exact integral_const_mul _ _
  rw [base];change |(∑s,_)-(∑s,sideWeight s*(g s).value y)|≤_
  rw [←sum_sub_distrib];apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro s _
  rw [←mul_sub,abs_mul,sideWeight_unit,one_mul];exact close s y
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.cube_regular_from_subfaces
