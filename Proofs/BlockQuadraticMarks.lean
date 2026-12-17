import PrimitiveHalfStrip
open MeasureTheory ProbabilityTheory Finset Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open EmpiricalMarks ShiftedInversion
variable {Ω:Type*}[MeasurableSpace Ω] {k:ℕ}

def blockMark (h:ℝ)(Y:Ω→V k){m:ℕ}(x:Fin m→Ω):V k:=fun j=>h^2*∑i,Y (x i) j

def blockSize (h:ℝ)(Y:Ω→V k){m:ℕ}(x:Fin m→Ω):ℝ:=∑j,(blockMark h Y x j)^2

theorem blockSize_moments (μ:Measure Ω)[IsProbabilityMeasure μ](h:ℝ)
    (Y:Ω→V k)(ym:Measurable Y)(yi:∀j,MemLp (fun x=>Y x j) 2 μ)(yc:∀j,∫x,Y x j ∂μ=0)
    (m:ℕ)(hm:0<m):let P:=Measure.pi (fun _:Fin m=>μ)
    Measurable (blockSize h Y (m:=m)) ∧ Integrable (blockSize h Y (m:=m)) P ∧
    (∫x,blockSize h Y x ∂P)=h^4*(m:ℝ)*∑j,∫x,(Y x j)^2 ∂μ:=by
  intro P
  have np:0<(m:ℝ):=by exact_mod_cast hm
  have mom(j:Fin k):=iid_mark_mean_square μ m hm (fun x=>Y x j) ((measurable_pi_apply j).comp ym) (yi j) (yc j)
  have id(j:Fin k)(x:Fin m→Ω):(blockMark h Y x j)^2=(h^2*(m:ℝ))^2*(meanMark (fun x=>Y x j) x)^2:=by
    dsimp [blockMark,meanMark];field_simp;ring
  have ii(j:Fin k):Integrable (fun x:Fin m→Ω=>(blockMark h Y x j)^2) P:=by
    simp_rw [id];exact (mom j).1.const_mul _
  have val(j:Fin k):(∫x:Fin m→Ω,(blockMark h Y x j)^2 ∂P)=h^4*(m:ℝ)*(∫x,(Y x j)^2 ∂μ):=by
    simp_rw [id];rw [integral_const_mul,(mom j).2];field_simp;ring
  refine ⟨?_,integrable_finset_sum _ (fun j _=>ii j),?_⟩
  · change Measurable (fun x:Fin m→Ω=>∑j,(h^2*∑i,Y (x i) j)^2)
    exact Finset.measurable_sum _ (fun j _=>((Finset.measurable_sum _ (fun i _=>((measurable_pi_apply j).comp ym).comp (measurable_pi_apply i))).const_mul _).pow_const 2)
  · unfold blockSize;rw [integral_finset_sum _ (fun j _=>ii j),Finset.mul_sum];apply sum_congr rfl;intro j _;exact val j

theorem sum_mark_sq (h:ℝ)(Y:Ω→V k){m l:ℕ}(x:Fin m→Ω)(y:Fin l→Ω):
    (∑j,(blockMark h Y x j+blockMark h Y y j)^2)≤2*(blockSize h Y x+blockSize h Y y):=by
  have u: (∑j,(blockMark h Y x j+blockMark h Y y j)^2)≤∑j,(2*(blockMark h Y x j)^2+2*(blockMark h Y y j)^2):=by
    apply sum_le_sum;intro j _;nlinarith only [sq_nonneg (blockMark h Y x j-blockMark h Y y j)]
  exact u.trans_eq (by simp only [blockSize,Finset.sum_add_distrib,←Finset.mul_sum];ring)

theorem block_scaled_strip {b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(m l:ℕ)(hm:0<m)(hl:0<l)(h R:ℝ)(f:Ω→ℝ)(fm:Measurable f)
    (wx:(Fin m→Ω)→ℝ)(wy:(Fin l→Ω)→ℝ)(a:ℝ),
    let P:=Measure.pi (fun _:Fin m=>μ)
    let Q:=Measure.pi (fun _:Fin l=>μ)
    (1/2≤h*sqrt (m:ℝ))→(1/2≤h*sqrt (l:ℝ))→2*b≤R→(m:ℝ)^2≤2*R→(l:ℝ)^2≤2*R→
    (∀t:ℝ,b≤|t|→|t|≤R→‖Cramer.phi μ (fun y=>t*f y)‖≤ρ)→
    Measurable wx→Measurable wy→Integrable wx P→Integrable wy Q→(∀x,0≤wx x)→(∀y,0≤wy y)→
    (P.prod Q).real {z| |h*(∑i,f (z.1 i))+h*(∑i,f (z.2 i))-a|≤wx z.1+wy z.2}≤
    2*C*((∫x,wx x ∂P)+(∫y,wy y ∂Q)+(m:ℝ)⁻¹+(l:ℝ)⁻¹):=by
  obtain ⟨C,cp,u⟩:=primitive_half_strip bp r0 r1
  refine ⟨C,cp,?_⟩
  intro Ω _ μ _ m l hm hl h R f fm wx wy a P Q ms ls bR mR lR gap xm ym xi yi xp yp
  let e:=C*((m:ℝ)⁻¹+(l:ℝ)⁻¹)
  have sm(a w:ℝ)(wp:0≤w):P.real {x| |h*(∑i,f (x i))-a|≤w}≤C*w+e:=by
    apply (u μ f fm m hm ms bR mR gap a w wp).trans
    dsimp [e];nlinarith only [mul_nonneg cp.le (inv_nonneg.mpr (Nat.cast_nonneg l:0≤(l:ℝ)))]
  have sl(a w:ℝ)(wp:0≤w):Q.real {x| |h*(∑i,f (x i))-a|≤w}≤C*w+e:=by
    apply (u μ f fm l hl ls bR lR gap a w wp).trans
    dsimp [e];nlinarith only [mul_nonneg cp.le (inv_nonneg.mpr (Nat.cast_nonneg m:0≤(m:ℝ)))]
  apply (unequal_face_charge P Q _ _ _ wx wy a C e (by fun_prop) (by fun_prop) xm ym xi yi xp yp (fun _ _ h=>h) sm sl).trans_eq
  dsimp [e];ring

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.block_scaled_strip
#print axioms SelfNormalized.EmpiricalCube.blockSize_moments
