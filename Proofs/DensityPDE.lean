import KernelWord

open MeasureTheory ProbabilityTheory Set Real Filter Metric
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder

def rootCoord {p:ℕ} (v:Params p) (i:Fin p) := sqrt (1+v (.inr i))
def argValue {p:ℕ} (v:Params p) (y:Vec p) (i:Fin p) := rootCoord v i*y i-v (.inl i)
def score {p:ℕ} (H:Matrix (Fin p) (Fin p) ℝ) (v:Params p) (y:Vec p) := H.mulVec (argValue v y)
def atSlot {p:ℕ} (v:Params p) (j:Slot p) (t:ℝ) := Function.update v j (v j+t)

private theorem atSlot_zero {p:ℕ} (v:Params p) (j:Slot p) : atSlot v j 0=v := by simp [atSlot]

private theorem shape_along {p:ℕ} (H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (f:ℝ→Vec p) (d:Vec p) (t:ℝ) (df:∀i,HasDerivAt (fun u=>f u i) (d i) t) :
    HasDerivAt (fun u=>shape H (f u)) (-(dotProduct d (H.mulVec (f t)))*shape H (f t)) t := by
  have diff:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ)
    (fun j _=>(df i).mul ((df j).const_mul (H i j))))
  have terms (i j:Fin p) : d i*(H i j*f t j)+f t i*(H i j*d j)=
      d i*(H i j*f t j)+d j*(H j i*f t i) := by rw [sym i j];ring
  have summ : (∑i,∑j,(d i*(H i j*f t j)+f t i*(H i j*d j)))=2*dotProduct d (H.mulVec (f t)) := by
    simp_rw [terms,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun i j=>d j*(H j i*f t i))]
    have dx : dotProduct d (H.mulVec (f t))=(∑i,∑j,d i*(H i j*f t j)) := by
      unfold dotProduct Matrix.mulVec dotProduct;simp_rw [Finset.mul_sum]
    rw [dx];ring
  have d2 : HasDerivAt (fun u=>GaussianOrthant.bil H (f u) (f u)) (2*dotProduct d (H.mulVec (f t))) t := by
    rw [←summ];exact diff
  have y:= (d2.neg.div_const 2).exp
  change HasDerivAt (fun u=>exp (-(GaussianOrthant.bil H (f u) (f u))/2)) _
    t
  convert y using 1;unfold shape;ring

private def nk {p:ℕ} (j:Fin p) (i:Fin p) : ℝ:=if i=j then -1 else 0

private theorem num_arg {p:ℕ} (v:Params p) (y:Vec p) (j i:Fin p) :
    HasDerivAt (fun t:ℝ=>argValue (atSlot v (.inl j) t) y i) (nk j i) 0 := by
  by_cases h:i=j
  · subst i
    simpa [argValue,atSlot,rootCoord,nk] using
      (hasDerivAt_const (0:ℝ) (rootCoord v j*y j)).sub ((hasDerivAt_id (0:ℝ)).const_add (v (.inl j)))
  · simpa [argValue,atSlot,rootCoord,nk,h] using hasDerivAt_const (0:ℝ) (argValue v y i)

private theorem num_first {p:ℕ} (H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (v:Params p) (y:Vec p) (j:Fin p) :
    HasDerivAt (fun t=>densityKernel H (atSlot v (.inl j) t) y) (score H v y j*densityKernel H v y) 0 := by
  have sh:=shape_along H sym (fun t=>argValue (atSlot v (.inl j) t) y) (nk j) 0 (num_arg v y j)
  have d : dotProduct (nk j) (H.mulVec (argValue (atSlot v (.inl j) 0) y))= -score H v y j := by
    simp [atSlot_zero,nk,dotProduct,score,ite_mul]
  simp only [atSlot_zero] at sh d
  rw [d,neg_neg] at sh
  let N:=∫z:Vec p, shape H z
  have h:=(sh.const_mul (∏i,rootCoord v i)).div_const N
  convert h using 1
  change score H v y j*((∏i,rootCoord v i)*shape H (argValue v y)/N)=_
  ring

private theorem num_score {p:ℕ} (H:Matrix (Fin p) (Fin p) ℝ) (v:Params p) (y:Vec p) (i j:Fin p) :
    HasDerivAt (fun t=>score H (atSlot v (.inl i) t) y j) (-H j i) 0 := by
  have D:=HasDerivAt.sum (u:=Finset.univ) (fun k _=>(num_arg v y i k).const_mul (H j k))
  have e : (∑k,H j k*nk i k)= -H j i := by simp [nk,mul_ite]
  rw [←e];exact D

def numSlope {p:ℕ} (H:Matrix (Fin p) (Fin p) ℝ) (i:Fin p) (v:Params p) (y:Vec p) := score H v y i*densityKernel H v y

theorem word_num_first {p:ℕ} (H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (v:Params p) (y:Vec p) (j:Fin p) :
    evalWord (fun z=>densityKernel H z y) [.inl j] v=numSlope H j v y := (num_first H sym v y j).deriv

theorem word_num_second {p:ℕ} (H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (v:Params p) (y:Vec p) (i j:Fin p) :
    evalWord (fun z=>densityKernel H z y) [.inl i,.inl j] v=
      (score H v y i*score H v y j-H i j)*densityKernel H v y := by
  change deriv (fun t:ℝ=>evalWord _ [.inl j] (atSlot v (.inl i) t)) 0=_
  simp_rw [word_num_first H sym]
  have h:=(num_score H v y i j).mul (num_first H sym v y i)
  rw [show (fun t=>numSlope H j (atSlot v (.inl i) t) y)=
      (fun t=>score H (atSlot v (.inl i) t) y j*densityKernel H (atSlot v (.inl i) t) y) by rfl,h.deriv,
    atSlot_zero,sym i j]
  ring

private def sc {p:ℕ} (v:Params p) (j:Fin p) := (2*rootCoord v j)⁻¹

private theorem scale_root {p:ℕ} (v:Params p) (j:Fin p) (hp:0<1+v (.inr j)) :
    HasDerivAt (fun t=>rootCoord (atSlot v (.inr j) t) j) (sc v j) 0 := by
  have h:=((hasDerivAt_id (0:ℝ)).const_add (v (.inr j))).const_add (1:ℝ)
  have d:=h.sqrt (by simpa using hp.ne')
  simpa [rootCoord,atSlot,sc] using d

private theorem scale_arg {p:ℕ} (v:Params p) (y:Vec p) (j i:Fin p) (hp:0<1+v (.inr j)) :
    HasDerivAt (fun t=>argValue (atSlot v (.inr j) t) y i) (if i=j then sc v j*y j else 0) 0 := by
  by_cases h:i=j
  · subst i
    simpa [argValue,atSlot] using ((scale_root v j hp).mul_const (y j)).sub_const (v (.inl j))
  · simpa [argValue,rootCoord,atSlot,h] using hasDerivAt_const (0:ℝ) (argValue v y i)

private theorem scale_first {p:ℕ} (H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (v:Params p) (y:Vec p) (j:Fin p) (hp:0<1+v (.inr j)) :
    2*(1+v (.inr j))*evalWord (fun z=>densityKernel H z y) [.inr j] v =
      (1-(argValue v y j+v (.inl j))*score H v y j)*densityKernel H v y := by
  classical
  let P:=∏i∈Finset.univ.erase j,rootCoord v i
  let N:=∫z:Vec p,shape H z
  let X (t:ℝ):=argValue (atSlot v (.inr j) t) y
  let d:Vec p:=fun i=>if i=j then sc v j*y j else 0
  have sh:=shape_along H sym X d 0 (fun i=>scale_arg v y j i hp)
  have x0:X 0=argValue v y := by simp [X,atSlot_zero]
  have dt:dotProduct d (H.mulVec (X 0))=sc v j*y j*score H v y j := by
    simp [x0,d,dotProduct,score,ite_mul]
  rw [dt,x0] at sh
  have dif:= (((scale_root v j hp).mul sh).const_mul P).div_const N
  have eq (t:ℝ) : densityKernel H (atSlot v (.inr j) t) y=
      P*(rootCoord (atSlot v (.inr j) t) j*shape H (X t))/N := by
    change ((∏i,rootCoord (atSlot v (.inr j) t) i)*shape H (X t))/N=_
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j),mul_assoc]
    have ep : (∏i∈Finset.univ.erase j,rootCoord (atSlot v (.inr j) t) i)=P := by
      apply Finset.prod_congr rfl;intro i hi
      simp [rootCoord,atSlot,(Finset.mem_erase.mp hi).1]
    rw [ep]
  have rootSQ:(rootCoord v j)^2=1+v (.inr j):=Real.sq_sqrt hp.le
  have rp:rootCoord v j≠0:=(sqrt_pos.mpr hp).ne'
  change 2*(1+v (.inr j))*deriv (fun t=>densityKernel H (atSlot v (.inr j) t) y) 0=_
  simp_rw [eq]
  rw [dif.deriv]
  simp only [atSlot_zero,x0]
  have D : densityKernel H v y=P*(rootCoord v j*shape H (argValue v y))/N := by
    simpa [x0,atSlot_zero] using eq 0
  rw [D,←rootSQ]
  simp only [sc,argValue,sub_add_cancel]
  by_cases hn:N=0
  · simp [hn]
  · field_simp [rp,hn];ring

/-- The pointwise PDE, before integrating over an arbitrary Borel set. -/
theorem density_scale_pde {p:ℕ} (R H:Matrix (Fin p) (Fin p) ℝ)
    (sym:∀i j,H i j=H j i) (inv:R*H=1) (v:Params p) (y:Vec p) (j:Fin p) (hp:0<1+v (.inr j)) :
    2*(1+v (.inr j))*evalWord (fun z=>densityKernel H z y) [.inr j] v =
      -v (.inl j)*evalWord (fun z=>densityKernel H z y) [.inl j] v -
      ∑i,R j i*evalWord (fun z=>densityKernel H z y) [.inl i,.inl j] v := by
  rw [scale_first H sym v y j hp,word_num_first H sym]
  simp_rw [word_num_second H sym]
  exact score_contraction R H inv (argValue v y) (fun i=>v (.inl i)) j _

/-- The scale differential equation for the original event probability,
at all source points near the origin. -/
theorem gaussianBoundary_scale_pde {p:ℕ} (A H:Matrix (Fin p) (Fin p) ℝ)
    (sym:∀i j,H i j=H j i) (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l)
    (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x) {v:Params p} (hv:v∈box p)
    {B:Set (Vec p)} (hb:MeasurableSet B) (j:Fin p) :
    2*(1+v (.inr j))*evalWord (gaussianBoundary A B) [.inr j] v =
      -v (.inl j)*evalWord (gaussianBoundary A B) [.inl j] v -
      ∑i,(A*A.transpose) j i*evalWord (gaussianBoundary A B) [.inl i,.inl j] v := by
  let D (w:List (Slot p)) (y:Vec p):=evalWord (fun z=>densityKernel H z y) w v
  have ig (w:List (Slot p)):Integrable (D w) (volume.restrict B):=
    (boundary_word_integral A H inv hl lo w hv hb).1.restrict
  have eqn (w:List (Slot p)):evalWord (gaussianBoundary A B) w v=∫y in B,D w y:=
    (boundary_word_integral A H inv hl lo w hv hb).2
  have hp:0<1+v (.inr j) := by
    have n : ‖v‖<1/2 := by simpa [box,mem_ball] using hv
    have b := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)).mp n.le (.inr j)
    rw [Real.norm_eq_abs] at b;linarith [(abs_le.mp b).1]
  have poly (y:Vec p) : 2*(1+v (.inr j))*D [.inr j] y =
      -v (.inl j)*D [.inl j] y - ∑i,(A*A.transpose) j i * D [.inl i,.inl j] y :=
    density_scale_pde _ H sym (Matrix.mul_eq_one_comm.mp inv) v y j hp
  simp_rw [eqn,←integral_const_mul]
  rw [←integral_finset_sum,←integral_sub]
  · exact integral_congr_ae (ae_of_all _ poly)
  · exact (ig [.inl j]).const_mul _
  · exact integrable_finset_sum _ (fun i _=>(ig [.inl i,.inl j]).const_mul _)
  · exact fun i _=>(ig [.inl i,.inl j]).const_mul _

end SelfNormalized.GrowingGaussian
