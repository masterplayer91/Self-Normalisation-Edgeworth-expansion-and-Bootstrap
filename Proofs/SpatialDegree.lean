import KernelWord
import MixedWords
import RealSourceJet
section
open MeasureTheory Real Set Filter Metric
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.OperatorCylinder SelfNormalized.GrowingGaussian

/-- A finite spatial polynomial with a fixed degree bound and smooth source
coefficients on the Gaussian parameter box. -/
inductive SpatialPoly {p:ℕ} : ℕ→(Params p→Vec p→ℝ)→Prop
  | coeff (c:Params p→ℝ) (smooth:ContDiffOn ℝ SmoothOrder c (box p)) : SpatialPoly 0 (fun v _=>c v)
  | coord (i:Fin p) : SpatialPoly 1 (fun _ y=>y i)
  | add {d f g} : SpatialPoly d f → SpatialPoly d g → SpatialPoly d (fun v y=>f v y+g v y)
  | mul {d e f g} : SpatialPoly d f → SpatialPoly e g → SpatialPoly (d+e) (fun v y=>f v y*g v y)
  | mono {d e f} : SpatialPoly d f → d≤e → SpatialPoly e f

theorem SpatialPoly.at_parameter {p d} {f:Params p→Vec p→ℝ} (h:SpatialPoly d f) (v:Params p) :
    ∃P:RealSourcePoly p,P.totalDegree≤d ∧ ∀y:Vec p,MvPolynomial.eval y P=f v y :=by
  induction h with
  | coeff c hc=>exact ⟨MvPolynomial.C (c v),by simp,fun _=>by simp⟩
  | coord i=>exact ⟨MvPolynomial.X i,by simp,fun _=>by simp⟩
  | add _ _ ih jh=>
    obtain ⟨P,pd,pe⟩:=ih;obtain ⟨Q,qd,qe⟩:=jh
    exact ⟨P+Q,(MvPolynomial.totalDegree_add ..).trans (max_le pd qd),fun y=>by rw [map_add,pe,qe]⟩
  | mul _ _ ih jh=>
    obtain ⟨P,pd,pe⟩:=ih;obtain ⟨Q,qd,qe⟩:=jh
    exact ⟨P*Q,(MvPolynomial.totalDegree_mul ..).trans (add_le_add pd qd),fun y=>by rw [map_mul,pe,qe]⟩
  | mono _ h ih=>obtain ⟨P,d,e⟩:=ih;exact ⟨P,d.trans h,e⟩

theorem SpatialPoly.source_derivative {p d} {f:Params p→Vec p→ℝ} (h:SpatialPoly d f) (j:Slot p) :
    ∃g:Params p→Vec p→ℝ,SpatialPoly d g ∧ ∀v∈box p,∀y,HasDerivAt (fun t=>f (move v j t) y) (g v y) 0 :=by
  induction h with
  | coeff c hc=>
    exact ⟨fun v _=>partialSlot j c v,.coeff _ (partial_smooth isOpen_ball hc j),fun v hv y=>along_d isOpen_ball hc j hv⟩
  | coord i=>
    exact ⟨fun _ _=>0,(SpatialPoly.coeff _ contDiffOn_const).mono (by decide),fun _ _ y=>hasDerivAt_const 0 (y i)⟩
  | @add d f g pf pg ih jh=>
    obtain ⟨F,pF,dF⟩:=ih;obtain ⟨G,pG,dG⟩:=jh
    exact ⟨fun v y=>F v y+G v y,pF.add pG,fun v hv y=>(dF v hv y).add (dG v hv y)⟩
  | @mul d e f g pf pg ih jh=>
    obtain ⟨F,pF,dF⟩:=ih;obtain ⟨G,pG,dG⟩:=jh
    refine ⟨fun v y=>F v y*g v y+f v y*G v y,(pF.mul pg).add (pf.mul pG),?_⟩
    intro v hv y
    simpa only [show move v j 0=v by simp [move]] using (dF v hv y).mul (dG v hv y)
  | mono pf h ih=>obtain ⟨g,pg,dg⟩:=ih;exact ⟨g,pg.mono h,dg⟩

theorem SpatialPoly.lin {p d} (r:Params p→ℝ) {f:Params p→Vec p→ℝ} (h:SpatialPoly d f)
    (hr:ContDiffOn ℝ SmoothOrder r (box p)): SpatialPoly d (fun v y=>r v*f v y) :=by
  simpa using (SpatialPoly.coeff r hr).mul h

theorem SpatialPoly.negate {p d} {f:Params p→Vec p→ℝ} (h:SpatialPoly d f):
    SpatialPoly d (fun v y=> -f v y):=by simpa using h.lin (fun _=> -1) contDiffOn_const

theorem SpatialPoly.sum {p d} {ι:Type*} (J:Finset ι) (f:ι→Params p→Vec p→ℝ) (hf:∀i,SpatialPoly d (f i)):
    SpatialPoly d (fun v y=>∑i∈J,f i v y) :=by
  classical
  induction J using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact (SpatialPoly.coeff _ contDiffOn_const).mono (Nat.zero_le _)
  | insert a J ha ih=>simpa only [Finset.sum_insert ha] using (hf a).add ih

private theorem positive_coord {p} (v:Params p) (hv:v∈box p) (i:Fin p):0<1+v (.inr i):=by
  have hn:‖v‖<1/2:=by simpa [box,Metric.mem_ball] using hv
  have c:|v (.inr i)|≤1/2:=(pi_norm_le_iff_of_nonneg (by norm_num:(0:ℝ)≤1/2)).mp hn.le _
  linarith [(abs_le.mp c).1]

private theorem root_smooth {p} (i:Fin p):ContDiffOn ℝ SmoothOrder (fun v:Params p=>rootCoord v i) (box p):=by
  apply (contDiffOn_const.add (contDiff_apply ℝ ℝ (Sum.inr (α:=Fin p) i)).contDiffOn).sqrt
  exact fun v hv=>(positive_coord v hv i).ne'

private theorem score_degree {p} (H:Matrix (Fin p) (Fin p) ℝ) (i:Fin p) :
    SpatialPoly 1 (fun v y=>score H v y i):=by
  change SpatialPoly 1 (fun v y=>∑j,H i j*argValue v y j)
  apply SpatialPoly.sum Finset.univ (fun j v y=>H i j*argValue v y j)
  intro j
  have u:= (SpatialPoly.coord j).lin (fun v:Params p=>rootCoord v j) (root_smooth j)
  have neg:=SpatialPoly.coeff (fun v:Params p=> -v (.inl j)) (contDiff_apply ℝ ℝ (Sum.inl (β:=Fin p) j)).contDiffOn.neg
  apply SpatialPoly.lin _ _ contDiffOn_const
  simpa only [argValue,sub_eq_add_neg] using u.add (neg.mono (by decide))

theorem density_generators {p} (R H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (inv:R*H=1) (j:Slot p):
    ∃f:Params p→Vec p→ℝ,SpatialPoly (degree j) f ∧ ∀v∈box p, ∀y,
      evalWord (fun z=>densityKernel H z y) [j] v=f v y*densityKernel H v y :=by
  cases j with
  | inl j=>exact ⟨fun v y=>score H v y j,score_degree H j,fun v hv y=>word_num_first H sym v y j⟩
  | inr j=>
    let u:=fun (v:Params p) (y:Vec p)=>score H v y j
    let sc:=fun (i:Fin p) (v:Params p) (y:Vec p)=>score H v y i*score H v y j-H i j
    let g:=fun (v:Params p) (y:Vec p)=> -v (.inl j)*u v y - ∑i,R j i*sc i v y
    let b:=fun v:Params p=>(2*(1+v (.inr j)))⁻¹
    have pp (i:Fin p):SpatialPoly 2 (sc i):=by
      have a:=(score_degree H i).mul (score_degree H j)
      have v:SpatialPoly 2 (fun (_:Params p) _=> -H i j):=(SpatialPoly.coeff _ contDiffOn_const).mono (by decide)
      simpa only [sc,sub_eq_add_neg] using a.add v
    have ss:=SpatialPoly.sum Finset.univ (fun i v y=>R j i*sc i v y) (fun i=>(pp i).lin _ contDiffOn_const)
    have nn:SpatialPoly 1 (fun v y=> -v (.inl j)*u v y):=
      (score_degree H j).lin _ (contDiff_apply ℝ ℝ (Sum.inl (β:=Fin p) j)).contDiffOn.neg
    have py:SpatialPoly 2 g:=by simpa only [g,sub_eq_add_neg] using (nn.mono (by decide : 1≤2)).add ss.negate
    have bs:ContDiffOn ℝ SmoothOrder b (box p):=
      (contDiffOn_const.mul (contDiffOn_const.add (contDiff_apply ℝ ℝ (Sum.inr (α:=Fin p) j)).contDiffOn)).inv
        (fun v hv=>mul_ne_zero (by norm_num) (positive_coord v hv j).ne')
    refine ⟨fun v y=>b v*g v y,py.lin _ bs,?_⟩
    intro v hv y
    have d:=density_scale_pde R H sym inv v y j (positive_coord v hv j)
    rw [word_num_first H sym] at d
    simp_rw [word_num_second H sym] at d
    have denom:2*(1+v (.inr j))≠0:=mul_ne_zero (by norm_num) (positive_coord v hv j).ne'
    calc
      _=(2*(1+v (.inr j)))⁻¹*(2*(1+v (.inr j))*evalWord (fun z=>densityKernel H z y) [.inr j] v):=by field_simp
      _=_:=by rw [d];simp only [g,u,b,sc,numSlope,sub_mul,Finset.sum_mul,mul_assoc]
end SelfNormalized.CutProjection
end
end
