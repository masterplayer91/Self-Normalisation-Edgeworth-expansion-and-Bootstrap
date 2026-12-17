import RowOmissionVariation
open Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeTensorMoments

theorem coefficient_rescale (i j:ℕ)(F:RowPlane→ℝ)(sf:ContDiffAt ℝ (i+j:ℕ) F 0)(c d:ℝ):
    rowCoefficient i j (fun w=>F (c*w.1,d*w.2))=c^i*d^j*rowCoefficient i j F:=by
  obtain ⟨G,sg,gf⟩:=global_germ sf
  let h:=fun w:RowPlane=>(c*w.1,d*w.2)
  have hc:Continuous h:=(continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hz:h 0=0:=by simp [h]
  have tr:Tendsto h (𝓝 0) (𝓝 0):=by simpa only [hz] using (hc.continuousAt (x:=0)).tendsto
  have eq:rowCoefficient i j (fun w=>G (h w))=rowCoefficient i j (fun w=>F (h w)):=coefficient_congr i j (tr.eventually gf)
  change rowCoefficient i j (fun w=>F (h w))=_
  rw [←eq,←coefficient_congr i j gf]
  have sgx(x:ℝ):ContDiff ℝ j (fun y=>G (c*x,y)):=(sg.of_le (by exact_mod_cast (show j ≤ i+j by omega))).comp (contDiff_const.prodMk contDiff_id)
  have sy:ContDiff ℝ i (fun x=>partialY j G (x,0)):=(partialY_smooth j i (by simpa only [Nat.add_comm] using sg)).comp (contDiff_id.prodMk contDiff_const)
  have v:(fun x:ℝ=>partialY j (fun w=>G (h w)) (x,0))=fun x=>d^j*partialY j G (c*x,0):=by
    funext x;unfold partialY h;dsimp only
    rw [show (fun y:ℝ=>G (c*x,d*y))=(fun y:ℝ=>(fun t=>G (c*x,t)) (d*y)) by rfl,iteratedDeriv_comp_const_mul (sgx x) d];simp only [mul_zero]
  unfold rowCoefficient;rw [v]
  have t:ContDiffAt ℝ i (fun x=>partialY j G (c*x,0)) 0:=(sy.comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [iteratedDeriv_const_mul t,show (fun x=>partialY j G (c*x,0))=(fun x=>(fun w=>partialY j G (w,0)) (c*x)) by rfl,
    iteratedDeriv_comp_const_mul sy c];simp only [mul_zero];ring

end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.coefficient_rescale
