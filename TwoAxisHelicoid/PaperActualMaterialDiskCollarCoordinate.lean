import TwoAxisHelicoid.PaperMaterialGraphAngleDistortion
import TwoAxisHelicoid.PaperRawDirichletParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- The actual maximal holomorphic end coordinate, read on any actual
bounded-slope blowdown graph, is an injective planar chart of distortion at most four. -/
theorem actual_material_graph_collar_coordinate (s:PaperSurface) {M:Set E3} (hs:s.image=M)
    (j:s.carrier≃ₜM) (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {U:Set ℂ} (op:IsOpen U) (f:ℂ→M) (fc:ContinuousOn f U) (inside:MapsTo f U d.source)
    {σ:ℝ} (sp:0<σ) {c n:E3} (unit:‖n‖=1) (h:ℂ→ℝ)
    (sm:ContDiffOn ℝ ∞ h U) (slope:∀z∈U,‖fderiv ℝ h z‖≤1)
    (graph:∀z∈U,σ • (f z:E3)=c+concentrationPlaneInclusion unit z+h z • n):
    ∃e:OpenPartialHomeomorph ℂ ℂ,e.source=U ∧ (e:ℂ→ℂ)=d ∘ f ∧
      ∀z∈U,ContDiffAt ℝ ∞ e z ∧ ∀v:ℂ,‖fderiv ℝ e z v‖^2≤4*|(fderiv ℝ e z).det| *‖v‖^2:=by
  let X:ℂ→E3:=fun z=>(d.symm z:E3)
  let Y:ℂ→E3:=fun z=>σ • X z
  let G:ℂ→ℂ:=d ∘ f
  obtain ⟨_,_,_,sx,ix,cx,_⟩:=raw_dirichlet_parameter s hs j jp normal hS d hd
  have data(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
      ∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2:=by
    have gz:G z∈d.target:=d.map_source (inside hz)
    have dx:ContDiffAt ℝ ∞ X (G z):=sx.contDiffAt (d.open_target.mem_nhds gz)
    have dg:fderiv ℝ Y (G z)=σ • fderiv ℝ X (G z):=
      ((dx.differentiableAt (by simp)).hasFDerivAt.const_smul σ).fderiv
    have cont:ContinuousAt G z:=(d.continuousAt (inside hz)).comp (fc.continuousAt (op.mem_nhds hz))
    apply material_graph_conformal_coordinate_distortion unit cont (dx.const_smul σ) _ _ _
      (sm.contDiffAt (op.mem_nhds hz)) (slope z hz)
    · filter_upwards [op.mem_nhds hz] with w hw
      change σ • ((d.symm (d (f w))):E3)=_
      rw [d.left_inv (inside hw),graph w hw]
    · intro v w eq
      rw [dg] at eq
      exact ix (G z) gz ((smul_right_injective E3 sp.ne') eq)
    · obtain ⟨orth,_⟩:=cx (G z) gz
      rw [dg,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right]
      change σ*(σ*inner ℝ (fderiv ℝ X (G z) 1) (fderiv ℝ X (G z) I))=0
      rw [orth,mul_zero,mul_zero]
    · rw [dg,smul_apply,smul_apply,norm_smul,norm_smul]
      exact congrArg _ (cx (G z) gz).2
  have inj:InjOn G U:=by
    intro z hz w hw eq
    have identical:=d.injOn (inside hz) (inside hw) eq
    have same:=congrArg (fun p:M=>σ • (p:E3)) identical
    rw [graph z hz,graph w hw] at same
    have projected:=congrArg (concentrationPlaneProjection unit) same
    obtain ⟨pj,pn,_,_⟩:=concentrationPlaneProjection_properties unit
    simpa only [map_add,map_smul,pj,pn,smul_zero,add_zero,add_right_inj] using projected
  obtain ⟨e,es,fn⟩:=regular_injective_planar_chart op (fun z hz=>(data z hz).1) (fun z hz=>(data z hz).2.1) inj
  refine ⟨e,es,fn,?_⟩
  intro z hz
  rw [fn]
  exact ⟨(data z hz).1,(data z hz).2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_material_graph_collar_coordinate
