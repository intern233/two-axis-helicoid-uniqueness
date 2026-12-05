import TwoAxisHelicoid.PaperEveryPositiveSphereOfEveryBlowdownOfANonfillableOriginalEndHasUniformThreeDimensionalAffineWidth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- A relation on just one exact spatial sphere of an upper blowdown
support forces the given original complex structure to extend analytically.
The affine plane may have a nonzero offset. -/
theorem paper_construction_2_9_part_2_from_one_coplanar_exact_sphere_in_an_upper_original_blowdown_support
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(ap:∀i,0<a i)(sh:Tendsto a (l:Filter ℕ) (𝓝 0))
    {L:Set E3}(outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {r:ℝ}(rp:0<r){v:E3}(unit:‖v‖=1){c:ℝ}(plane:∀x∈L,‖x‖=r→inner ℝ x v=c):
    letI:=T
    ∃W:ChartedSpace ℂ (OnePoint M),letI:=W
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=T
  by_contra no
  obtain ⟨d,dp,wide⟩:=failure_of_the_prescribed_filling_forces_uniform_affine_width_on_each_exact_sphere_of_every_original_blowdown_support s hs normal hT no
  obtain ⟨x,xl,xr,off⟩:=wide ap sh L outside r rp v unit c
  rw [plane x xl xr,sub_self,abs_zero] at off
  exact off.not_ge (mul_pos dp rp).le

/-- In original physical units a thin sequence of single material spheres
already suffices. Neither the normal, the offset nor the spheres' radii
are fixed in advance. -/
theorem paper_construction_2_9_part_2_from_arbitrarily_far_thin_exact_original_spheres_even_for_moving_affine_planes
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (thin:∀ε>0,∀B>0,∃R≥B,∃v:E3,‖v‖=1 ∧ ∃c:ℝ,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      ‖y‖=R→|inner ℝ y v-c|≤ε*R):
    letI:=T
    ∃W:ChartedSpace ℂ (OnePoint M),letI:=W
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=T
  by_contra no
  obtain ⟨d,dp,B,bp,wide⟩:=failure_of_the_prescribed_filling_forces_uniform_width_against_every_affine_plane_on_every_large_exact_original_sphere s hs normal hT no
  obtain ⟨R,large,v,unit,c,slab⟩:=thin d dp B bp
  obtain ⟨p,pr,off⟩:=wide R large v unit c
  exact off.not_ge (slab _ pr)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_from_one_coplanar_exact_sphere_in_an_upper_original_blowdown_support
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_from_arbitrarily_far_thin_exact_original_spheres_even_for_moving_affine_planes
