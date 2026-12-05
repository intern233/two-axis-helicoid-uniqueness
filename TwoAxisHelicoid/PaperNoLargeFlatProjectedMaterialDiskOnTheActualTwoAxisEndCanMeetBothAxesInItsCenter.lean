import TwoAxisHelicoid.PaperTheActualHorizontalAndVerticalLinesAreOrthogonalDiametersInOneHolomorphicEndChart
import TwoAxisHelicoid.PaperOnAnySufficientlyLargePunctureAvoidingMaterialDiskTheCentralImageCannotMeetBothAxialDiameters
import TwoAxisHelicoid.PaperGenuineProjectedMaterialSectionsHaveUniformDistortionInTheActualInducedPuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- Outside one true compact material core, the center of a sufficiently
large embedded disk with small normal tilt and a regular holomorphic
parameter for its physical projection cannot meet both original axes.
The projection and its spatial scale may vary freely from disk to disk. -/
theorem large_transverse_projected_disks_in_the_end_of_the_original_two_axis_surface_cannot_meet_both_axes_on_the_central_unit_disk
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    ∃(C:Set M)(B:ℝ),IsCompact C ∧ 1<B ∧
    ∀(m:E3)(P:E3→L[ℝ]ℂ),‖m‖=1 → (∀w,‖fixedNormalProjection m w‖=‖P w‖) →
    ∀(U:Set ℂ),IsOpen U→closedBall (0:ℂ) B⊆U→
    ∀(f:ℂ→M),ContinuousOn f U→InjOn f U→MapsTo f U Cᶜ→
    ∀(H:ℂ→ℂ),AnalyticOnNhd ℂ H U→(∀z∈U,deriv H z≠0)→(∀z∈U,P (f z:E3)=H z)→
    (∀z∈U,‖N (f z)-m‖≤1/2 ∨ ‖N (f z)+m‖≤1/2)→
    ¬∃z∈closedBall (0:ℂ) 1,∃w∈closedBall (0:ℂ) 1,(f z:E3)∈x1Axis ∧ (f w:E3)∈x3Axis:=by
  let _:=S
  obtain ⟨D,ρ,hD,rp,_,axes⟩:=the_two_original_material_axes_are_exactly_the_two_orthogonal_diameters_near_the_genuine_puncture hm normal hS ax az
  let V:=D.coord.source ∩ D.coord ⁻¹' ball (0:ℂ) ρ
  have ov:IsOpen V:=D.coord.isOpen_inter_preimage isOpen_ball
  have tail:V∈cocompact M:=by
    have src:D.coord.source∈cocompact M:=by simpa only [compl_compl] using D.compact_core.compl_mem_cocompact
    exact inter_mem src (D.to_zero (ball_mem_nhds _ rp))
  obtain ⟨A,ca,sub⟩:=mem_cocompact.mp tail
  have cv:IsCompact Vᶜ:=ca.of_isClosed_subset ov.isClosed_compl (fun x hx=>by by_contra h;exact hx (sub h))
  obtain ⟨B,bp,no⟩:=a_large_embedded_planar_disk_of_fixed_distortion_omitting_zero_cannot_meet_both_orthogonal_axes_on_its_central_unit_disk (K:=4) (by norm_num)
  refine ⟨Vᶜ,B,cv,bp,?_⟩
  intro m P mu iso U op disk f cont inj stay H hol reg proj tilt bad
  have inV:MapsTo f U V:=by simpa only [compl_compl] using stay
  have inside:MapsTo f U D.coord.source:=fun _ hz=>(inV hz).1
  obtain ⟨s,hs⟩:=hm
  have emb:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨e,es,fn,control⟩:=any_genuine_material_section_with_a_regular_holomorphic_plane_projection_has_bounded_distortion_in_the_induced_chart
    s hs j (fun _=>rfl) normal hS D.coord hD mu P iso op f cont inj inside hol reg proj tilt
  apply no e (es.symm ▸ disk) (fun z hz=>by rw [fn];exact D.coord_ne_zero (inside (disk (ball_subset_closedBall hz))))
    (fun z _ h=>(control z (disk (mem_closedBall_zero_iff.mpr h))).1.of_le (by simp))
    (fun z _ h=>(control z (disk (mem_closedBall_zero_iff.mpr h))).2)
  obtain ⟨z,hz,w,hw,hx,hy⟩:=bad
  have central:closedBall (0:ℂ) 1⊆U:=(closedBall_subset_closedBall bp.le).trans disk
  have real:=axes (f z) (inside (central hz)) (mem_ball_zero_iff.mp (inV (central hz)).2)
  have imag:=axes (f w) (inside (central hw)) (mem_ball_zero_iff.mp (inV (central hw)).2)
  refine ⟨z,hz,w,hw,?_,?_⟩ <;> rw [fn]
  · exact real.1.mp hx
  · exact imag.2.mp hy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.large_transverse_projected_disks_in_the_end_of_the_original_two_axis_surface_cannot_meet_both_axes_on_the_central_unit_disk
