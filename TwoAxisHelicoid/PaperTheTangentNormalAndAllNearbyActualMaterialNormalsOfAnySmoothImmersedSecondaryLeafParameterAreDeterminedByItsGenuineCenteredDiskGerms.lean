import TwoAxisHelicoid.PaperInEveryGenuineCurvatureRegularTranslatedOriginalWindowTheWholeClippedConnectedComponentOfEachNearbyPhysicalSeedLiesInTheInnerEighthOfItsOwnEmbeddedTangentGraph
import TwoAxisHelicoid.PaperChartNormalPullbackSign
import TwoAxisHelicoid.SmoothImmersionLeftInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace
/-- A parameter follows the actual moving-surface disk germs and stays in
their curvature-regular locus. No initialization of ordered sheet data,
local graph lifts, or second variation is part of this definition. -/
structure RegularCenteredMaterialTrack {s:PaperSurface} (q:ℕ→s.carrier) (b:ℕ→ℝ) (l:Ultrafilter ℕ) (X:ℂ→E3) (Ω:Set ℂ) : Prop where
  germ : ∀z∈Ω,∃Q:CenteredOriginalLimitDisk s q b l,∃u∈ball (0:ℂ) Q.radius,
    coordinateToEuclidean (Q.position u)=X z ∧ Filter.map X (𝓝 z)≤Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u)
  curvature : ∀z∈Ω,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,
    let Y:=centeredCurvatureDilation s.position (q i) (b i)
    dist (coordinateToEuclidean (Y v)) (X z)<R → surfaceCurvatureScale Y v≤B
/-- An immersed parameter whose germ lies in an actual disk has the same
unoriented normal. Every sufficiently close original seed therefore has
its normal arbitrarily close up to sign to the parameter normal. -/
theorem RegularCenteredMaterialTrack.original_normals_near_a_smooth_parameter_approach_its_own_unoriented_normal
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    {z:ℂ}(iz:z∈Ω)(sf:ContDiffAt ℝ ∞ F z)(inj:Injective (fderiv ℝ F z)):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    ∀ε>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) (coordinateToEuclidean (F z))<d →
      coreNormalDistance (N p) (euclideanUnitChartNormal F z)<ε := by
  intro Z N ε ep
  obtain ⟨Q,u,iu,eq,germ⟩:=track.germ z iz
  have atU:Q.position u=F z:=surfaceCartesianEquiv.symm.injective eq
  obtain ⟨ψ,U,op,um,sp,left⟩:=smooth_local_left_inverse (Q.analytic u iu).contDiffAt (Q.regular u iu)
  let g:=ψ ∘ F
  have gu:g z=u:=by dsimp only [g,Function.comp_apply];rw [←atU];exact left u um
  have dg:DifferentiableAt ℝ g z:=((atU ▸ sp).comp z sf).differentiableAt (by simp)
  have incl:(coordinateToEuclidean ∘ Q.position) '' U∈Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 u):=Filter.image_mem_map (op.mem_nhds um)
  have factor:F=ᶠ[𝓝 z] Q.position ∘ g:=by
    filter_upwards [germ incl] with w hw
    obtain ⟨v,iv,same⟩:=hw
    have eqw:Q.position v=F w:=surfaceCartesianEquiv.symm.injective same
    dsimp only [g,Function.comp_apply];rw [←eqw,left v iv]
  have ornt:=actual_normal_sign_of_chart_factor factor dg (gu ▸ (Q.analytic u iu).differentiableAt) inj (gu ▸ Q.regular u iu)
  dsimp only at ornt
  rw [gu] at ornt
  have signed:euclideanUnitChartNormal F z=euclideanUnitChartNormal Q.position u ∨ euclideanUnitChartNormal F z= -euclideanUnitChartNormal Q.position u:=by
    rcases abs_eq_abs.mp (ornt.1.trans (abs_one.symm)) with pos|neg
    · exact Or.inl (by simpa only [pos,one_smul] using ornt.2)
    · exact Or.inr (by simpa only [neg,neg_one_smul] using ornt.2)
  obtain ⟨d,dp,angles⟩:=Q.all_nearby_material_normals_approach_its_actual_unoriented_normal_under_a_physical_curvature_bound finer bp normal iu (by simpa only [eq,Function.comp_apply] using track.curvature z iz) ε ep
  refine ⟨d,dp,?_⟩
  filter_upwards [angles] with i angle p near
  have h:=angle p (by simpa only [eq,Function.comp_apply] using near)
  rcases signed with pos|neg
  · exact pos ▸ min_lt_iff.mpr h
  · rw [neg];simpa only [coreNormalDistance,sub_neg_eq_add,←sub_eq_add_neg,min_comm] using (min_lt_iff.mpr h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.original_normals_near_a_smooth_parameter_approach_its_own_unoriented_normal
