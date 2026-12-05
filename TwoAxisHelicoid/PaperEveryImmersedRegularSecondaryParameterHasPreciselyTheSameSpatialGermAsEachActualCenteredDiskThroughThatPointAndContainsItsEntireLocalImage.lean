import TwoAxisHelicoid.PaperTheTangentNormalAndAllNearbyActualMaterialNormalsOfAnySmoothImmersedSecondaryLeafParameterAreDeterminedByItsGenuineCenteredDiskGerms
import TwoAxisHelicoid.PaperOpenPhysicalPatchParameters
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff
/-- A regular two-dimensional immersion tracking an actual disk is locally
open in that disk. Its germ therefore agrees with that of every other
actual original disk through the same spatial mark. -/
theorem RegularCenteredMaterialTrack.every_actual_disk_through_a_regular_immersed_parameter_point_has_exactly_its_parameter_image_germ
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i)
    {F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    {z:ℂ}(iz:z∈Ω)(sf:ContDiffAt ℝ ∞ F z)(inj:Injective (fderiv ℝ F z))
    (L:CenteredOriginalLimitDisk s q b l){v:ℂ}(iv:v∈ball (0:ℂ) L.radius)(atV:L.position v=F z):
    Filter.map L.position (𝓝 v)=Filter.map F (𝓝 z) := by
  obtain ⟨Q,u,iu,eq,germ⟩:=track.germ z iz
  have atU:Q.position u=F z:=surfaceCartesianEquiv.symm.injective eq
  rw [L.equal_spatial_germs bp Q iv iu (atV.trans atU.symm)]
  obtain ⟨ψ,U,op,um,sp,left⟩:=smooth_local_left_inverse (Q.analytic u iu).contDiffAt (Q.regular u iu)
  let g:=ψ ∘ F
  have gu:g z=u:=by dsimp only [g,Function.comp_apply];rw [←atU];exact left u um
  have sg:ContDiffAt ℝ ∞ g z:=(atU ▸ sp).comp z sf
  have incl:(coordinateToEuclidean ∘ Q.position) '' U∈Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u):=Filter.image_mem_map (op.mem_nhds um)
  have factor:F=ᶠ[𝓝 z] Q.position ∘ g:=by
    filter_upwards [germ incl] with w hw
    obtain ⟨a,ia,same⟩:=hw
    have eqw:Q.position a=F w:=surfaceCartesianEquiv.symm.injective same
    dsimp only [g,Function.comp_apply];rw [←eqw,left a ia]
  have calcD:=fderiv_comp z (gu ▸ (Q.analytic u iu).differentiableAt) (sg.differentiableAt (by simp))
  have gi:Injective (fderiv ℝ g z):=by
    intro x y h
    apply inj
    rw [factor.fderiv_eq (𝕜:=ℝ),calcD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h]
  have sur:Surjective (fderiv ℝ g z):=LinearMap.surjective_of_injective (f:=(fderiv ℝ g z).toLinearMap) gi
  have neighborhood:Filter.map g (𝓝 z)=𝓝 u:=by rw [←gu];exact (sg.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sur)
  rw [Filter.map_congr factor,←Filter.map_map,neighborhood]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.every_actual_disk_through_a_regular_immersed_parameter_point_has_exactly_its_parameter_image_germ
