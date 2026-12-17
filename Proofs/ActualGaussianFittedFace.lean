import UniformCentralTaylor
open MeasureTheory Real Metric Set Filter
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open CubeDensityChart Specification Experiments
abbrev FaceSpace (p:ℕ):=Entries p × Vec p × ℝ

def centeredEntries {p:ℕ}(x:FaceSpace p):Entries p:=fun i j=>x.1 i j-x.2.1 i*x.2.1 j

def fittedGaussianFace {p:ℕ}(j:Fin p)(x:FaceSpace p):ℝ:=
    sqrt (x.1 j j)*scatterRadius p (centeredEntries x,x.2.2)

def faceBase {p:ℕ}(s:Model p):FaceSpace p:=(s.2.1,0,s.2.2)

theorem centeredEntries_smooth (p:ℕ):ContDiff ℝ 2 (@centeredEntries p):=by
  apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
  have x:ContDiff ℝ 2 (fun u:FaceSpace p=>u.1 i j):=((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec p) i).comp contDiff_fst))
  have w(i:Fin p):ContDiff ℝ 2 (fun u:FaceSpace p=>u.2.1 i):=(contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
  exact x.sub ((w i).mul (w j))

theorem fitted_coordinate_exact (p:ℕ){v κ K η B:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η)
    (s:Model (p+1))(hs:s∈scatterClass (p+1) v κ K η B)(j:Fin (p+1)):
    ContDiffAt ℝ 2 (fittedGaussianFace j) (faceBase s) ∧
    fittedGaussianFace j (faceBase s)=sqrt (s.2.1 j j)*factorRadius (Matrix.of s.1) s.2.2:=by
  obtain ⟨sm,eq⟩:=scatter_witness p 2 (by decide) vp kp Kp ep hs
  have ce:centeredEntries (faceBase s)=s.2.1:=by funext i j;simp [faceBase,centeredEntries]
  have inmap:ContDiff ℝ 2 (fun x:FaceSpace (p+1)=>(centeredEntries x,x.2.2)):=
    (centeredEntries_smooth _).prodMk (contDiff_snd.comp contDiff_snd)
  have pos:0<s.2.1 j j:=vp.trans_le (hs.2.2.2.1 j)
  have en:ContDiff ℝ 2 (fun x:FaceSpace (p+1)=>x.1 j j):=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Vec (p+1)) j).comp contDiff_fst)
  have mp:(centeredEntries (faceBase s),(faceBase s).2.2)=s.2:=by rw [ce];rfl
  have sm':ContDiffAt ℝ 2 (scatterRadius (p+1)) (centeredEntries (faceBase s),(faceBase s).2.2):=mp.symm ▸ sm
  have q:ContDiffAt ℝ 2 (scatterRadius (p+1) ∘ (fun x:FaceSpace (p+1)=>(centeredEntries x,x.2.2))) (faceBase s):=sm'.comp (faceBase s) inmap.contDiffAt
  exact ⟨(en.contDiffAt.sqrt pos.ne').mul q,
    by unfold fittedGaussianFace;rw [mp,eq];rfl⟩

theorem face_direction_even {p:ℕ}(s:Model p)(j:Fin p)(v:Vec p)(t:ℝ):
    fittedGaussianFace j (faceBase s+(-t) • ((0,v,0):FaceSpace p))=
    fittedGaussianFace j (faceBase s+t • ((0,v,0):FaceSpace p)):=by
  have ids:centeredEntries (faceBase s+(-t) • ((0,v,0):FaceSpace p))=centeredEntries (faceBase s+t • ((0,v,0):FaceSpace p)):=by
    funext i k;simp [centeredEntries,faceBase,smul_eq_mul]
  unfold fittedGaussianFace
  rw [ids]
  simp [faceBase]

theorem fitted_coordinate_mean_derivative (p:ℕ){v κ K η B:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η)
    (s:Model (p+1))(hs:s∈scatterClass (p+1) v κ K η B)(j:Fin (p+1))(u:Vec (p+1)):
    fderiv ℝ (fittedGaussianFace j) (faceBase s) (0,u,0)=0:=by
  let F:=fittedGaussianFace j
  let x:=faceBase s
  let d:=((0,u,0):FaceSpace (p+1))
  let line:=fun t:ℝ=>x+t • d
  let D:=(fderiv ℝ F x) d
  have hd:HasDerivAt line d 0 :=by
    simpa only [line,zero_add,one_smul] using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const d)
  have fd:HasFDerivAt F (fderiv ℝ F x) x:=((fitted_coordinate_exact p vp kp Kp ep s hs j).1.differentiableAt (by norm_num)).hasFDerivAt
  have d1:HasDerivAt (fun t:ℝ=>F (line t)) D 0:=fd.comp_hasDerivAt_of_eq 0 hd (by simp [line])
  have d2:HasDerivAt (fun t:ℝ=>F (line (-t))) (D * (-1)) 0:=by
    have t:=d1.comp_of_eq (0:ℝ) (hasDerivAt_id (0:ℝ)).neg (by simp)
    simpa [Function.comp_def] using t
  have eq:(fun t:ℝ=>F (line (-t)))=(fun t:ℝ=>F (line t)):=funext (face_direction_even s j u)
  rw [eq] at d2;have h:=d1.unique d2
  change D=0
  linarith

/-- For the actual fitted, centered-scatter Gaussian cube coordinate: one
radius and constant work for the whole spectral class and level interval.
The fitted mean has no linear term. -/
theorem fitted_gaussian_face_taylor (p:ℕ){v κ K η B:ℝ}(vp:0<v)(kp:0<κ)(Kp:0<K)(ep:0<η)
    (j:Fin (p+1)):
    ∃δ H:ℝ,0<δ ∧ 0≤H ∧ ∀s∈scatterClass (p+1) v κ K η B,
    let L:=fderiv ℝ (fittedGaussianFace j) (faceBase s)
    ‖L‖≤H ∧ ∀(D:Entries (p+1))(w:Vec (p+1)),‖((D,w,0):FaceSpace (p+1))‖≤δ →
      |fittedGaussianFace j (faceBase s+(D,w,0))-sqrt (s.2.1 j j)*factorRadius (Matrix.of s.1) s.2.2-
        L (D,0,0)|≤H*‖((D,w,0):FaceSpace (p+1))‖^2:=by
  let A:=scatterClass (p+1) v κ K η B
  have cp:IsCompact (faceBase '' A):=(compact_scatter _ _ _ _ _ _).image (by unfold faceBase;fun_prop)
  have sm(y:FaceSpace (p+1))(hy:y∈faceBase '' A):ContDiffAt ℝ 2 (fittedGaussianFace j) y:=by
    obtain ⟨s,hs,rfl⟩:=hy;exact (fitted_coordinate_exact p vp kp Kp ep s hs j).1
  obtain ⟨δ,H,dp,hp,bd⟩:=uniform_local_tangent (fittedGaussianFace j) _ cp sm
  refine ⟨δ,H,dp,hp,?_⟩
  intro s hs L
  obtain ⟨jbd,jt⟩:=bd (faceBase s) ⟨s,hs,rfl⟩
  refine ⟨jbd,?_⟩
  intro D w dw
  have eq: L (D,w,0)=L (D,0,0):=by
    rw [show ((D,w,0):FaceSpace (p+1))=(D,0,0)+(0,w,0) by ext <;>simp,map_add]
    simp only [L,fitted_coordinate_mean_derivative p vp kp Kp ep s hs j w,add_zero]
  have h:=jt (D,w,0) dw
  rw [(fitted_coordinate_exact p vp kp Kp ep s hs j).2] at h
  simpa only [←eq] using h
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.fitted_gaussian_face_taylor
