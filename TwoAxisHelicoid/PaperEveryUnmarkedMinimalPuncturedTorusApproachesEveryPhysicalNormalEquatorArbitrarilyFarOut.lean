import TwoAxisHelicoid.PaperRemoteConnectedPlaneSectionsInAnyUnmarkedPhysicalDirectionForceItsTrueHeightDoublePole
import TwoAxisHelicoid.PaperConformalFillOfTransverseOriginalEnd
import TwoAxisHelicoid.PaperEveryHolomorphicOnePointFillingOfTheActualSurfaceSuppliesAGenuineHolomorphicPuncturedDiskChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- Every fixed plane normal has arbitrarily distant original normals as
close to its equator as desired on an arbitrary unmarked original minimal
punctured torus. Uniform transversality would give a conformal puncture and
a single graph exterior, and hence two independent meromorphic heights. -/
theorem every_unmarked_original_minimal_punctured_torus_has_arbitrarily_far_normals_near_each_equator
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (n:E3) (un:‖n‖=1) (R δ:ℝ) (dp:0<δ):
    ∃ p:s.carrier, R<‖coordinateToEuclidean (s.position p)‖ ∧
      |inner ℝ n (N (coordinateToEuclidean (s.position p)))|<δ := by
  let _:=S
  let _:=hS.1
  by_contra! uniform
  have filling:=paper_construction_2_9_part_2_of_original_transverse_end s hs normal hS un dp (R:=R) uniform
  obtain ⟨E,he⟩:=a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate ⟨s,hs⟩ hS filling
  let X:=coordinateToEuclidean ∘ s.position
  let f:s.carrier→M:=fun p=>⟨X p,hs ▸ mem_range_self p⟩
  have cf:Continuous f:=(surfaceCartesianEquiv.symm.toHomeomorph.continuous.comp s.closedEmbedding.continuous).subtype_mk _
  have surj:Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨p,e⟩:=hs.symm ▸ hx
    exact ⟨p,Subtype.ext e⟩
  let J:=concentrationPlaneInclusion un
  have proj:=concentrationPlaneProjection_properties un
  have mer (v:ℂ) (unit:‖v‖=1):MeromorphicAt (paperChartDirectionalHeight N E.coord (J v)) 0 := by
    apply (connected_sufficiently_remote_sections_force_the_actual_directional_height_double_pole ⟨s,hs⟩ normal hS E he (J v) ((proj.2.2.2 _).trans unit) (max R 0) ?_).1
    intro c high
    have sections:=uniform_original_transversality_gives_preconnected_remote_sections_in_all_in_plane_directions s (hs.symm ▸ normal) un dp uniform v unit c high
    have eq:{q:M | inner ℝ (q:E3) (J v)=c}=f '' {p:s.carrier | inner ℝ (X p) (J v)=c} := by
      ext q
      constructor
      · intro h
        obtain ⟨p,rfl⟩:=surj q
        exact ⟨p,h,rfl⟩
      · rintro ⟨p,h,rfl⟩
        exact h
    rw [eq]
    exact sections.image _ cf.continuousOn
  have cross:=any_two_meromorphic_physical_height_directions_of_any_unmarked_minimal_punctured_torus_are_parallel ⟨s,hs⟩ normal hS E he (J 1) (J I) (mer 1 norm_one) (mer I norm_I)
  let a:=WithLp.ofLp (J 1)
  let b:=WithLp.ofLp (J I)
  have zero : a ⨯₃ b=0:=congrArg WithLp.ofLp cross
  have dot (x y:ℂ):WithLp.ofLp (J x) ⬝ᵥ WithLp.ofLp (J y)=inner ℝ x y := by
    rw [←paper_inner_coordinates]
    exact (normalReferencePlaneCoordinates un).inner_map_map x y
  have det:=cross_dot_cross a b a b
  rw [zero,zero_dotProduct] at det
  change 0=(WithLp.ofLp (J 1) ⬝ᵥ WithLp.ofLp (J 1))*(WithLp.ofLp (J I) ⬝ᵥ WithLp.ofLp (J I)) -
    (WithLp.ofLp (J 1) ⬝ᵥ WithLp.ofLp (J I))*(WithLp.ofLp (J I) ⬝ᵥ WithLp.ofLp (J 1)) at det
  simp [dot] at det
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_minimal_punctured_torus_has_arbitrarily_far_normals_near_each_equator
