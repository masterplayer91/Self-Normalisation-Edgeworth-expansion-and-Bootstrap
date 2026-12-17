import FixedRectangle
noncomputable section
namespace SelfNormalized.FixedRectangle
open Specification Experiments MeasureTheory PopulationAssembly Set Filter
open scoped Topology
/-- Nonnegative-threshold signed orthants, on arbitrary subsets of the coordinates,
control every fixed-dimensional rectangle. Infinite, coincident, strict and weak
endpoints are allowed. The measures can be the two sides of a signed difference. -/
theorem rectangles_of_positive_orthants {p} (U V:Measure (Vec p)) [IsFiniteMeasure U] [IsFiniteMeasure V]
    {E:ℝ}(h:∀I:Fin p→Set ℝ,(∀j,simple (I j))→|U.real (box I)-V.real (box I)|≤E)
    (S:Set (Vec p))(rs:isRectangle S):|U.real S-V.real S|≤5^p*E:=by
  obtain ⟨I,ord,rfl⟩:=rs
  let B(m:ℕ):=box (fun j=> I j∩Set.Icc (-(m:ℝ)) m)
  have ev(m:ℕ):|U.real (B m)-V.real (B m)|≤5^p*E:=by
    have t:=bounded U V h Finset.univ (fun j=> I j∩Set.Icc (-(m:ℝ)) m)
      (fun j _=>⟨(ord j).inter Set.ordConnected_Icc,⟨-(m:ℝ),fun x hx=>hx.2.1⟩,⟨(m:ℝ),fun x hx=>hx.2.2⟩⟩) (by simp)
    simpa only [Finset.card_univ,Fintype.card_fin] using t
  have mono:Monotone B:=by
    intro i j ij x hx k
    obtain ⟨mem,lo,up⟩:=hx k
    have c:(i:ℝ)≤j:=by exact_mod_cast ij
    exact ⟨mem,by linarith,by linarith⟩
  have union:(⋃m,B m)=box I:=by
    ext x;simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m,h⟩ j;exact (h j).1
    · intro mem
      obtain ⟨m,hm⟩:=exists_nat_ge (∑j,|x j|)
      refine ⟨m,fun j=>⟨mem j,?_⟩⟩
      exact abs_le.mp ((Finset.single_le_sum (fun i _=>abs_nonneg (x i)) (Finset.mem_univ j)).trans hm)
  have td(μ:Measure (Vec p))[IsFiniteMeasure μ]:Tendsto (fun m=>μ.real (B m)) atTop (𝓝 (μ.real (box I))):=by
    have t:=tendsto_measure_iUnion_atTop (μ:=μ) mono
    rw [union] at t
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp t
  exact le_of_tendsto ((td U).sub (td V)).abs (Eventually.of_forall ev)

end SelfNormalized.FixedRectangle
