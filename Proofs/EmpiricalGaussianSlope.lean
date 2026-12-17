import EmpiricalGaussianDensity
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalGaussian
open Experiments Specification OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil)

def testSet {p:ℕ}(absTarget:Bool)(t:ℝ):Set (Vec p):={x | ∀j, (if absTarget then |x j| else x j)≤t}
def diagonalCdf {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ)(absTarget:Bool)(t:ℝ):ℝ:=
  (factorLaw A).real (testSet absTarget t)
theorem test_meas (p:ℕ)(a:Bool)(t:ℝ):MeasurableSet (testSet (p:=p) a t):=by
  unfold testSet
  simp only [Set.setOf_forall]
  cases a <;> apply MeasurableSet.iInter <;> intro j <;> simp only [Bool.false_eq_true,if_false,if_true] <;> apply measurableSet_le _ measurable_const <;> fun_prop

def slab (p:ℕ)(s t v w:ℝ):Set (Vec (p+1)) :=
  univ.pi (fun j:Fin (p+1)=>if j=0 then Ioc s t else Ioc v w)
theorem slab_meas (p:ℕ)(s t v w:ℝ):MeasurableSet (slab p s t v w):=by
  apply MeasurableSet.univ_pi
  intro j;split <;> exact measurableSet_Ioc
theorem slab_finite (p:ℕ)(s t v w:ℝ):volume (slab p s t v w)≠⊤:= by
  unfold slab
  rw [volume_pi_pi]
  apply ENNReal.prod_ne_top
  intro j _;split <;> exact measure_Ioc_lt_top.ne
theorem slab_volume (p:ℕ){s t v w:ℝ}(st:s≤t)(vw:v≤w):
    volume.real (slab p s t v w)=(t-s)*(w-v)^p:=by
  rw [measureReal_def,slab,volume_pi_pi,ENNReal.toReal_prod,Fin.prod_univ_succ]
  simp only [if_pos rfl,Fin.succ_ne_zero,if_false]
  simp [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr st),ENNReal.toReal_ofReal (sub_nonneg.mpr vw)]

theorem slope_on_band (p:ℕ) (A H:Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    (inv:H*(A*A.transpose)=1){l u B L U v w:ℝ}(lp:0<l)(up:0≤u)(Bn:0≤B)
    (lo:∀x,l*qsize x≤bil H x x)(hi:∀x,bil H x x≤u*qsize x)
    (absTarget:Bool)(vw:v<w)(left:-B≤L)(right:U≤B)(vB:-B≤v)(wB:w≤B)
    (vW:∀z∈Ioc v w,(if absTarget then |z| else z)≤L)
    (posL:absTarget=true → 0≤L):
    ∀s∈Icc L U,∀t∈Icc L U,s≤t →
    (floorDensity (p+1) l u B*(w-v)^p)*(t-s)≤diagonalCdf A absTarget t-diagonalCdf A absTarget s:=by
  intro s hs t ht st
  let D:=slab p s t v w
  have co(x)(hx:x∈D)(j:Fin (p+1)):x j∈(if j=0 then Ioc s t else Ioc v w):=hx j (mem_univ _)
  have sub:D⊆testSet absTarget t\testSet absTarget s:=by
    intro x hx
    have z:=co x hx 0
    simp only [if_pos rfl] at z
    constructor
    · intro j
      by_cases e:j=0
      · subst j
        cases absTarget
        · exact z.2
        · simpa only [if_true,abs_of_nonneg ((posL rfl).trans (hs.1.trans z.1.le))] using z.2
      · have vj:=co x hx j
        rw [if_neg e] at vj
        exact (vW (x j) vj).trans ht.1
    · intro all
      have h:=all 0
      cases absTarget
      · exact (not_le.mpr z.1) h
      · exact (not_le.mpr z.1) ((le_abs_self _).trans h)
  let μ:=factorLaw A
  have tset:testSet (p:=p+1) absTarget s⊆testSet absTarget t:=fun _ h j=>(h j).trans st
  have bd:=bounded_mass_lower A H inv lp up Bn lo hi D (slab_meas ..) (slab_finite p s t v w) (by
    intro x hx j
    have hj:=co x hx j
    split at hj
    · exact abs_le.mpr ⟨left.trans (hs.1.trans hj.1.le),hj.2.trans (ht.2.trans right)⟩
    · exact abs_le.mpr ⟨vB.trans hj.1.le,hj.2.trans wB⟩)
  change _≤μ.real _-μ.real _
  rw [←measureReal_diff tset (test_meas ..)]
  apply le_trans _ (measureReal_mono sub)
  dsimp only [D] at bd
  rw [slab_volume p st vw.le] at bd
  convert bd using 1 <;> ring
end SelfNormalized.EmpiricalGaussian
