import NativeJointRank
import ParentAffineTarget
import RankStagePropagation
open MeasureTheory Real Set Filter Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir EmpiricalEndpoint EmpiricalCube
open PolynomialBandShift (Frame)

theorem fitted_program_from_affine (p q:ℕ)(F:Frame (p+1) q 3){κ K η b ρ D J:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(bp:0<b)(rp:0≤ρ)(rl:ρ<1)(dp:0<D)(jp:0≤J)(flag:Bool)
    (affine:affineParentProgram F κ K η b ρ D flag):fittedProgramKernel F κ K η b ρ D J flag:=by
  classical
  let W:=3*J*(1+256*((p+1:ℕ):ℝ))
  let V:=max J W
  have vp:0≤V:=jp.trans (le_max_left ..)
  obtain ⟨g,L,δ,gp,lp,δp,ak⟩:=affine
  obtain ⟨C,cp,jk⟩:=native_joint_rank p (B:=1+D) kp Kp ep eu bp rp rl vp flag
  refine ⟨max 2 g,8*C+L,δ,lt_max_of_lt_left (by norm_num),(by positivity),δp,?_⟩
  filter_upwards [jk,ak] with n joint estimate
  intro inst M P mp std mom spec gap cap price a ac t Z bad ok
  let μ:Measure (Vec (p+1)):=P
  let pr:=Measure.pi (fun _:Fin n=>μ)
  haveI:IsProbabilityMeasure μ:=P.2
  haveI:IsProbabilityMeasure pr:=Measure.pi.instIsProbabilityMeasure _
  let h:=(sqrt (n:ℝ))⁻¹;let X:=capRow (p:=p+1) (D*sqrt n)
  let data:Rows n (p+1)→Rows n (p+1):=fun z i=>X (z i)
  let r:=fun y=>1+‖X y‖;let ε:=parentPrice (p+1) n M;let β:=8*ε
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have ep₀:0≤ε:=by dsimp only [ε,parentPrice];positivity
  have mf:0≤maxFreq n (p+1):=by unfold maxFreq;positivity
  have g₂:=local_band_cut (mul_le_mul_of_nonneg_right (le_max_left 2 g) mf) gap
  have gf:=local_band_cut (mul_le_mul_of_nonneg_right (le_max_right 2 g) mf) gap
  obtain ⟨A,src⟩:=native_bounded_parent (n:=n) P dp.le kp F std mom spec g₂ cap
  have nb:8*(1+((p+1:ℕ):ℝ)*M)/(n:ℝ)=β:=by dsimp only [β,ε,parentPrice];ring
  rw [nb] at src
  let G:=fun z:Rows n (p+1)=>effectiveNumeratorCut h (data z) (t (data z))
  have ae:data=ᵐ[pr]id:=canonical_array_ae P D cap
  have ex:pr.real (data ⁻¹' Z)=pr.real Z:=by
    apply measureReal_congr;filter_upwards [ae] with z hz;change (data z∈Z)=(z∈Z);rw [hz];rfl
  have eb:pr.real (data ⁻¹' Z)≤V*β:=by
    rw [ex];apply bad.trans
    change J*ε≤V*(8*ε)
    exact mul_le_mul (le_max_left ..) (by linarith) ep₀ vp
  have width(z:Rows n (p+1))(safe:z∉data ⁻¹' Z)(j:Fin (p+1)):
    |G z j-correctedFace flag j (fullFaceState h X a z)|≤V*fourthWidth h r z:=by
    obtain ⟨ws,s⟩:=ok (data z) safe
    have w:=fitted_cutoff_face_width flag X a z (t (data z)) jp ws s j
    exact w.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by dsimp only [fourthWidth];positivity))
  have bound:=joint P F X A (by norm_num) src a ac G (data ⁻¹' Z) eb width
  have xt:pr.real {w|∀j,h*(∑i,X (w i) j)≤G w j}=cutoffCoverage P t:=by
    apply measureReal_congr;filter_upwards [ae] with w ww
    change (∀j,h*(∑i,data w i j)≤effectiveNumeratorCut h (data w) (t (data w)) j)=(maximum .upper w≤t w)
    rw [←effective_cutoff_event h hp,ww];rfl
  change |pr.real {w|∀j,h*(∑i,X (w i) j)≤G w j}-affineCoverage (n:=n) flag P D a|≤C*β at bound
  rw [xt] at bound
  have e:=estimate P mp std mom spec gf cap price a ac
  have tr:=abs_add_le (cutoffCoverage P t-affineCoverage (n:=n) flag P D a)
    (affineCoverage (n:=n) flag P D a-levelCenter (n:=n) flag P a)
  rw [sub_add_sub_cancel] at tr
  exact (tr.trans (add_le_add bound e)).trans_eq (by dsimp only [β,ε];ring)
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.fitted_program_from_affine
