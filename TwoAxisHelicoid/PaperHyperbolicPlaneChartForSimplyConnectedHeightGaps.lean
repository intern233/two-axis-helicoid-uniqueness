import TwoAxisHelicoid.PaperHarmonicHeightOnOrientedLeafComponent
import TwoAxisHelicoid.PaperSimplyConnectedCoverEquivalence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function InnerProductSpace Matrix Manifold
open scoped Topology ContDiff Manifold Classical RealInnerProductSpace

/-- A simply connected actual leaf with nonconstant positive height has
a global smooth plane chart. Its oriented lift is hyperbolic by the
parabolic Liouville theorem applied to the physical height. -/
theorem BlowdownRegularAtlas.simply_connected_varying_positive_height_has_plane_chart
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (xr:x∈L \ S) {n:E3}
    (above:∀ y∈A.leaf x, 0 < inner ℝ n y)
    (vary:∃ y∈A.leaf x, inner ℝ n y ≠ inner ℝ n x) :
    letI := A.intrinsicLeafTopology xr
    letI := A.intrinsicLeafChartedSpace xr
    SimplyConnectedSpace (IntrinsicBlowdownLeaf A x) →
      ∃ h : ℂ ≃ₜ IntrinsicBlowdownLeaf A x, IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ h := by
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeafChartedSpace xr
  let _ := A.intrinsicLeaf_isManifold xr
  let _ := LeafOrientedDoubleCover.topology A xr
  let _ := LeafOrientedDoubleCover.chartedSpace A xr
  let _ := LeafOrientedDoubleCover.isManifold_complex A xr
  let _ := LeafOrientedComponent.topology A xr
  let _ := LeafOrientedComponent.chartedSpace A xr
  let _ := LeafOrientedComponent.isManifold_complex A xr
  let _ := LeafOrientedComponent.t2Space A xr
  let _ := LeafOrientedComponent.connectedSpace A xr
  let _ := LeafOrientedComponent.pathConnectedSpace A xr
  let _ := LeafOrientedComponent.noncompactSpace A xr (A.intrinsicLeaf_noncompact xr)
  intro sc
  let _ := sc
  let _ : LocallyPathConnectedSpace (IntrinsicBlowdownLeaf A x) := ChartedSpace.locallyPathConnectedSpace ℂ _
  let p : LeafOrientedComponent A xr :=
    ⟨LeafOrientedDoubleCover.basePoint A xr,mem_connectedComponent⟩
  let X := LeafOrientedComponent.proj A xr
  obtain ⟨home,he⟩ := connected_cover_homeomorph_of_simply_connected X (LeafOrientedComponent.isCoveringMap_proj A xr) p
  let _ : SimplyConnectedSpace (LeafOrientedComponent A xr) := home.toHomotopyEquiv.simplyConnectedSpace
  let m := surfaceCartesianEquiv n
  let h := fun q:LeafOrientedComponent A xr => m ⬝ᵥ IntrinsicBlowdownLeaf.cartesian A q.1.point
  have coord (q:LeafOrientedComponent A xr) : h q = inner ℝ n (X q).position := by
    change surfaceCartesianEquiv n ⬝ᵥ surfaceCartesianEquiv (X q).position = _
    rw [←disk_cartesian_inner]
    rfl
  have green : HasPerronGreenFunction (LeafOrientedComponent A xr) p := by
    rcases perron_green_dichotomy p with good|par
    · exact good
    · have sup (q:LeafOrientedComponent A xr) : SurfaceSubharmonicAt (fun w=> -h w) q := by
        obtain ⟨F,hol,real⟩ := A.oriented_leaf_height_has_harmonic_germ xr m q
        exact SurfaceHarmonicGerm.subharmonicAt ⟨fun w=> -F w,hol.neg,real.mono fun w hw=>by simp [h,hw]⟩
      have flat := parabolic_superharmonic_bounded_below_const par sup (m := 0)
        (fun q=>by rw [coord];exact (above _ (X q).mem_leaf).le)
      obtain ⟨v,ve,neq⟩ := vary
      obtain ⟨u,hu⟩ := (LeafOrientedComponent.surjective_proj A xr) (⟨v,ve⟩:IntrinsicBlowdownLeaf A x)
      obtain ⟨w,hw⟩ := (LeafOrientedComponent.surjective_proj A xr) (⟨x,A.mem_leaf_self x⟩:IntrinsicBlowdownLeaf A x)
      have eq := flat u w
      rw [coord,coord] at eq
      change X u = _ at hu
      change X w = _ at hw
      rw [hu,hw] at eq
      exact False.elim (neq eq)
  obtain ⟨d⟩ := simply_connected_hyperbolic_plane_diffeomorph p green
  refine ⟨d.toHomeomorph.trans home,?_⟩
  have eq : (fun z:ℂ=>home (d z)) = X ∘ d := funext (fun z=>he (d z))
  change IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z:ℂ=>home (d z))
  rw [eq]
  intro z
  exact IsLocalDiffeomorphAt.comp (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) (K:=𝓘(ℝ,ℂ))
    (M:=ℂ) (N:=LeafOrientedComponent A xr) (P:=IntrinsicBlowdownLeaf A x) (n:=∞)
    (d.isLocalDiffeomorph z) (LeafOrientedComponent.isLocalDiffeomorph_proj A xr (d z))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.simply_connected_varying_positive_height_has_plane_chart
