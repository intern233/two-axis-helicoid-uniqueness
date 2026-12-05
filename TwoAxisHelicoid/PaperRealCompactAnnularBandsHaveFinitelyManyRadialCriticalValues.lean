import TwoAxisHelicoid.PaperMaterialHarmonicRadiusHasLocallyFiniteCriticalValuesAndSaddles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff Manifold

/-- On each compact material region of a real harmonic immersion there are
only finitely many physical critical radii and finitely many nonminimum critical
points. Each nonminimum critical point is isolated among *all* critical points. -/
theorem compact_harmonic_bands_have_finite_radial_critical_values_and_nonminimum_points
    {S:Type}[TopologicalSpace S][ChartedSpace ℂ S](X:S→Fin 3→ℝ)
    (charts:∀e∈atlas ℂ S,HarmonicImmersionChart X e){K:Set S}(compact:IsCompact K):
    let f:=fun w=>‖coordinateToEuclidean (X w)‖^2
    let E:=K∩{w|¬spinSurfaceRegularAt f w}
    let C:=E∩{w|¬IsLocalMin f w}
    (f '' E).Finite ∧ C.Finite ∧ ∀p∈C,∀ᶠ z in 𝓝 p,¬spinSurfaceRegularAt f z→z=p:=by
  classical
  intro f E C
  have near(p:S):∀ᶠ z in 𝓝 p,¬spinSurfaceRegularAt f z→f z=f p ∧ (z=p ∨ IsLocalMin f z) ∧ (¬IsLocalMin f p→z=p):=
    material_harmonic_radius_has_locally_isolated_nonminimum_critical_points X charts p
  choose U sub op inside using fun p:K=>mem_nhds_iff.mp (near p)
  have cover:K⊆⋃p:K,U p:=fun p pk=>mem_iUnion.mpr ⟨⟨p,pk⟩,inside _⟩
  obtain ⟨F,all⟩:=compact.elim_finite_subcover U op cover
  let V:Set S:=Subtype.val '' (F:Set K)
  have finite:V.Finite:=F.finite_toSet.image _
  have levels:f '' E⊆f '' V:=by
    rintro _ ⟨z,⟨zk,bad⟩,rfl⟩
    obtain ⟨p,inF,zv⟩:=mem_iUnion₂.mp (all zk)
    exact ⟨p,⟨p,inF,rfl⟩,(sub p zv bad).1.symm⟩
  have marked:C⊆V:=by
    rintro z ⟨⟨zk,bad⟩,no⟩
    obtain ⟨p,inF,zv⟩:=mem_iUnion₂.mp (all zk)
    exact ⟨p,inF,((sub p zv bad).2.1.resolve_right no).symm⟩
  exact ⟨(finite.image f).subset levels,finite.subset marked,fun p hp=>(near p).mono fun z h bad=>(h bad).2.2 hp.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_harmonic_bands_have_finite_radial_critical_values_and_nonminimum_points
