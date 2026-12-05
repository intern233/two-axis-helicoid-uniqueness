import TwoAxisHelicoid.PaperGenuineConformalCollarChartsHaveUniformProjectedDifferentialBoundsAtSmallTilt
import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- A physically specified continuous and injective logarithmic sheet in an
actual end chart is a smooth planar chart of uniformly bounded distortion.
No derivatives of its parametrization occur among the assumptions. -/
theorem an_original_logarithmic_material_sheet_defines_a_bounded_distortion_chart_in_the_true_collar
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀w,‖fixedNormalProjection m w‖=‖P w‖)
    {U:Set ℂ}(op:IsOpen U)(f:ℂ→M)(cont:ContinuousOn f U)(inj:InjOn f U)(inside:MapsTo f U d.source)
    {p:ℂ}(pn:p≠0)(proj:∀z∈U,P (f z:E3)=Complex.exp z*p)
    (tilt:∀z∈U,‖N (f z)-m‖≤1/2 ∨ ‖N (f z)+m‖≤1/2):
    ∃e:OpenPartialHomeomorph ℂ ℂ,e.source=U ∧ (e:ℂ→ℂ)=d ∘ f ∧ ∀z∈U,ContDiffAt ℝ ∞ e z ∧
      ∀v:ℂ,‖fderiv ℝ e z v‖^2≤4*|(fderiv ℝ e z).det| *‖v‖^2:=by
  let G:=d ∘ f
  let Y:=fun w:ℂ=>P (d.symm w:E3)
  have atZ(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
      ∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2:=by
    have tc:ContinuousAt G z:=(d.continuousAt (inside hz)).comp (cont.continuousAt (op.mem_nhds hz))
    have dom:G z∈d.target:=d.map_source (inside hz)
    have phys:d.symm (G z)=f z:=d.left_inv (inside hz)
    obtain ⟨sm,lam,lp,bound⟩:=a_true_round_collar_coordinate_at_small_physical_tilt_has_a_uniform_projection_condition_number s hs j jp normal hS d atlas mu P iso dom
      (by rw [phys];exact tilt z hz)
    apply logarithmic_projection_section_bounded_distortion pn tc sm lp bound
    filter_upwards [op.mem_nhds hz] with w hw
    change P (d.symm (d (f w)):E3)=Complex.exp w*p
    rw [d.left_inv (inside hw)]
    exact proj w hw
  have gi:InjOn G U:=fun _ ha _ hb eq=>inj ha hb (d.injOn (inside ha) (inside hb) eq)
  obtain ⟨e,src,fn⟩:=regular_injective_planar_chart op (fun z hz=>(atZ z hz).1) (fun z hz=>(atZ z hz).2.1) gi
  exact ⟨e,src,fn,fun z hz=>by rw [fn];exact ⟨(atZ z hz).1,(atZ z hz).2.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_original_logarithmic_material_sheet_defines_a_bounded_distortion_chart_in_the_true_collar
