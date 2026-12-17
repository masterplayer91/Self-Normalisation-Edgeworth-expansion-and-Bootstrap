import JointPhysicalFit
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 2000000
set_option maxRecDepth 2400

/-- Joint polynomial dependence on the omitted rows and the reference scatter. -/
theorem joint_total_mark (p r:ℕ)(j:ℝ):
    ContDiff ℝ r (fun u:Entries p×PathDomain p=>totalMark j u.1 u.2):=by
  let base:=fun u:Entries p×PathDomain p=>totalMark j 0 u.2
  have smooth:ContDiff ℝ r base:=(marks_polynomial j 0).comp contDiff_snd
  let sm:=fun u:Entries p×PathDomain p=>remainderScale j u.2
  have sc:ContDiff ℝ r sm:=contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))))
  have eq:(fun u:Entries p×PathDomain p=>totalMark j u.1 u.2)=fun u=>((base u).1,
      sm u • u.1 + (base u).2.1, (base u).2.2):=by
    funext u;ext a b <;> simp [totalMark,base,sm,add_assoc]
  rw [eq]
  exact (contDiff_fst.comp smooth).prodMk (((sc.smul contDiff_fst).add (contDiff_fst.comp (contDiff_snd.comp smooth))).prodMk
    (contDiff_snd.comp (contDiff_snd.comp smooth)))

abbrev Nuisance(p:ℕ) := Entries p×Entries p×ℝ
abbrev ParamPath(p:ℕ) := ((ℝ×(Nuisance p×PairRow p))×ℝ)×ℝ
def nuisance {p:ℕ}(u:ParamPath p):Nuisance p:=u.1.1.2.1
def rowPath {p:ℕ}(u:ParamPath p):PathDomain p:=(((u.1.1.1,u.1.1.2.2),u.1.2),u.2)
def jointReference {p:ℕ}(j C:ℝ)(q c:FisherState p→ℝ)(k:FisherState p→Tensor p 4)
    (g:FisherState p→Slots p 3→Slots p 3→ℝ)(u:ParamPath p):ℝ:=
  let n:=nuisance u
  referenceOrdinate j n.1 n.2.1 q n.2.2 C
    (fun S=>c (S,n.2.2)) (fun S=>k (S,n.2.2)) (fun S=>g (S,n.2.2)) (rowPath u)

theorem joint_reference_regular {p:ℕ}(r:ℕ)(r1:1≤r)(j C:ℝ)(q c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)
    (g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)(e:Nuisance (p+1))(v:PairRow (p+1))
    (dg:∀i,e.1 i i=1)(hd:0<Matrix.det e.2.1)(qpos:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C)
    (qc:Continuous q)(cc:Continuous c)(kc:∀l,Continuous (fun s=>k s l))(gc:∀l m,Continuous (fun s=>g s l m))
    (qr:ContDiffAt ℝ r q (e.1,e.2.2))(cr:ContDiffAt ℝ r c (e.1,e.2.2))
    (kr:∀l,ContDiffAt ℝ r (fun s=>k s l) (e.1,e.2.2))(gr:∀l m,ContDiffAt ℝ r (fun s=>g s l m) (e.1,e.2.2)):
    ContDiffAt ℝ r (jointReference j C q c k g) (((0,(e,v)),0),0):=by
  let E:=ParamPath (p+1)
  letI:MeasurableSpace E:=borel _
  letI:BorelSpace E:=⟨rfl⟩
  letI:FiniteDimensional ℝ (Tensor (p+1) 3):=FiniteDimensional.finiteDimensional_pi ℝ
  letI:FiniteDimensional ℝ (Tensor (p+1) 4):=FiniteDimensional.finiteDimensional_pi ℝ
  letI:FiniteDimensional ℝ (Tensor (p+1) 3×Tensor (p+1) 4):=Module.Finite.prod
  letI:FiniteDimensional ℝ (Entries (p+1)×Tensor (p+1) 3×Tensor (p+1) 4):=Module.Finite.prod
  letI:FiniteDimensional ℝ (RawRow (p+1)):=Module.Finite.prod
  letI:FiniteDimensional ℝ (PairRow (p+1)):=Module.Finite.prod
  letI:FiniteDimensional ℝ (Nuisance (p+1)):=Module.Finite.prod
  letI:FiniteDimensional ℝ (Nuisance (p+1)×PairRow (p+1)):=Module.Finite.prod
  letI:FiniteDimensional ℝ (ℝ×Nuisance (p+1)×PairRow (p+1)):=Module.Finite.prod
  letI:FiniteDimensional ℝ ((ℝ×Nuisance (p+1)×PairRow (p+1))×ℝ):=Module.Finite.prod
  letI:FiniteDimensional ℝ E:=Module.Finite.prod
  let b:E:=(((0,(e,v)),0),0)
  let R:=fun u:E=>(nuisance u).1
  let H:=fun u:E=>(nuisance u).2.1
  let a:=fun u:E=>(nuisance u).2.2
  have ex:ContDiff ℝ r (nuisance (p:=p+1)):=contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
  have A:ContDiff ℝ r a:=contDiff_snd.comp (contDiff_snd.comp ex)
  have SR:ContDiff ℝ r R:=contDiff_fst.comp ex
  have SH:ContDiff ℝ r H:=contDiff_fst.comp (contDiff_snd.comp ex)
  have P:ContDiff ℝ r (rowPath (p:=p+1)):=(((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))).prodMk (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  let m:=fun u:E=>totalMark j (R u) (rowPath u)
  have MR:ContDiff ℝ r m:=(joint_total_mark _ r j).comp (SR.prodMk P)
  have mb:m b=baseAxes e.1:=anchor_marks j e.1 v
  let dens:=fun z:Vec (p+1)×E=>gaussianKernel (pathQ j (R z.2) (H z.2) (rowPath z.2)) (pathMean j (R z.2) (rowPath z.2)) z.1
  let fit:=fun u:E×Vec (p+1)=>jointRadius q c k g ((m u.1,u.2),a u.1)
  let B:=fun u:E×Vec (p+1)=>((m u.1,u.2),a u.1)
  have BR:ContDiff ℝ r B:=((MR.comp contDiff_fst).prodMk contDiff_snd).prodMk (A.comp contDiff_fst)
  have di(y:Vec (p+1)):ContDiffAt ℝ r dens (y,b):=by
    have rr(u):0<e.1 u u:=by rw [dg];norm_num
    have d(i:Fin (p+1)):ContDiffAt ℝ r (fun z:E=>sqrt ((m z).2.1 i i)) b:=by
      have M:ContDiff ℝ r (fun z:E=>(m z).2.1 i i):=(contDiff_apply ℝ ℝ i).comp
        ((contDiff_apply ℝ (Vec (p+1)) i).comp (contDiff_fst.comp (contDiff_snd.comp MR)))
      exact M.contDiffAt.sqrt (by simpa [mb,baseAxes] using (rr i).ne')
    have rem:ContDiff ℝ r (fun u:E=>remainderScale j (rowPath u)):=by
      have rr:ContDiff ℝ r (remainderScale (p:=p+1) j):=contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)))
      exact rr.comp P
    have den:remainderScale j (rowPath b)≠0:=by simp [b,rowPath,remainderScale]
    have mp:ContDiffAt ℝ r (fun u:E=>pathQ j (R u) (H u) (rowPath u)) b:=by
      apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro l
      have hh:ContDiff ℝ r (fun z:E=>H z i l):=(contDiff_apply ℝ ℝ l).comp ((contDiff_apply ℝ (Vec (p+1)) i).comp SH)
      exact ((((d i).mul hh.contDiffAt).mul (d l)).div rem.contDiffAt den)
    have mv:ContDiffAt ℝ r (fun u:E=>pathMean j (R u) (rowPath u)) b:=by
      apply contDiffAt_pi.mpr;intro i
      have num:ContDiff ℝ r (fun u:E=>(rowPath u).1.2*(firstRow (rowPath u)).1 i+(rowPath u).2*(secondRow (rowPath u)).1 i):=by
        have u:ContDiff ℝ r (fun w:PathDomain (p+1)=>w.1.2*(firstRow w).1 i+w.2*(secondRow w).1 i):=
          ((contDiff_snd.comp contDiff_fst).mul ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))).add (contDiff_snd.mul ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))))
        exact u.comp P
      exact num.contDiffAt.div (d i) (by change sqrt ((m b).2.1 i i)≠0;rw [mb];exact (sqrt_pos.mpr (rr i)).ne')
    have he:pathQ j (R b) (H b) (rowPath b)=e.2.1:=reference_precision_base j e.1 e.2.1 dg v
    exact kernel_local _ _ b (by rw [he];exact hd) mp mv y
  have fm:Measurable fit:=((joint_radius_continuous q c k g qc cc kc gc).comp BR.continuous).measurable
  have fbase(y):fit (b,y)=q (e.1,e.2.2):=by change jointRadius _ _ _ _ ((m b,y),e.2.2)=_;rw [mb];apply joint_radius_at_anchor
  have fr(y):ContDiffAt ℝ r fit (b,y):=by
    have eq:B (b,y)=((baseAxes e.1,y),e.2.2):=Prod.ext (Prod.ext mb rfl) rfl
    have pos(i):0<e.1 i i:=by rw [dg];norm_num
    exact (eq ▸ joint_radius_smooth r q c k g e.1 e.2.2 pos qr cr kr gr y).comp (b,y) BR.contDiffAt
  have out:=native_cube_smooth p r r1 fit fm dens (fun u=>kernel_continuous (pathQ j (R u) (H u) (rowPath u)) (pathMean j (R u) (rowPath u))) b qpos cap fbase (fun y _=>fr y) di
  exact out

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.joint_reference_regular
