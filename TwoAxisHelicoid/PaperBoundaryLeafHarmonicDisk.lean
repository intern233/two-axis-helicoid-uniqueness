import TwoAxisHelicoid.PaperBoundaryHalfspacePlaneCover
import TwoAxisHelicoid.PaperAffineHalfspaceNegativeDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Manifold Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- If the height varies, a leaf whose singular accumulation is confined to
the bounding plane has a full harmonic disk cover centered at any given point.
No stability, multiplicity or conformal type is specified as a premise. -/
theorem BlowdownRegularAtlas.halfspace_boundary_level_or_harmonic_disk
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (o:E3) (unit:‖T‖≤1)
    (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T (q.position-o))
    (boundary:∀ z∈closure (A.leaf x),z∈S→T (z-o)=0)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (p:IntrinsicBlowdownLeaf A x):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    (∃ d:ℝ,0<d ∧ A.leaf x⊆{z:E3|T (z-o)=d}) ∨
    ∃ P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x,Surjective P ∧ IsCoveringMap P ∧
      IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P ∧
      ∃ G:ℂ→IntrinsicBlowdownLeaf A x,G 0=p ∧ (∀ w:RiemannUnitDisk,G w.1=P w) ∧
        let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ G
        ∀ w∈unitDiskOpen,(∀ j,HarmonicAt (fun z=>Y z j) w) ∧ ConformalCoordinateDerivatives Y w ∧ Injective (fderiv ℝ Y w) := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let X:=fun q:IntrinsicBlowdownLeaf A x=>q.position-o
  obtain ⟨F,onto,cover,loc⟩:=A.halfspace_boundary_smooth_plane_cover finer reg T o unit positive boundary bounded hits outside
  obtain ⟨e₀,src₀,tar₀,real₀,spec₀⟩:=A.real_plane_cover_harmonic_parameter reg F loc
  obtain ⟨lift,hl⟩:=onto p
  obtain ⟨e,src,tar',center,real,spec⟩:=recenter_actual_full_harmonic_chart e₀ src₀ tar₀ real₀ spec₀ lift
  have tar:e.target=univ ∨ e.target=ball (0:ℂ) 1:=tar' ▸ tar₀
  rcases tar with entire|disk
  · left
    have ontoE:Surjective e.symm:=fun w=>⟨e w,e.left_inv (src ▸ mem_univ _)⟩
    have harm:∀ z,HarmonicAt (X ∘ (F ∘ e.symm)) z:=by
      let Z:=fun w=>coordinateToEuclidean ((Y ∘ F) (e.symm w))-o
      have same:X ∘ (F ∘ e.symm)=Z:=funext fun w=>congrArg (fun v:E3=>v-o) (surfaceEuclidean_toCartesian _).symm
      rw [same]
      intro z
      exact (physical_geometry_of_harmonic_immersion_chart e spec (entire ▸ mem_univ z)).1.sub (harmonicAt_const o)
    have flat:=halfspace_entire_cover_height_constant X (F ∘ e.symm) (onto.comp ontoE) T positive harm
    exact ⟨T (X p),positive p,fun z hz=>flat ⟨z,hz⟩ p⟩
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x:=F ∘ D
    refine Or.inr ⟨P,onto.comp D.surjective,cover.comp_homeomorph D.toHomeomorph,?_,F ∘ e.symm,?_,fun _=>rfl,?_⟩
    · intro w
      exact IsLocalDiffeomorphAt.comp (K:=𝓘(ℝ,ℂ)) (P:=IntrinsicBlowdownLeaf A x) (D.isLocalDiffeomorph w) (loc (D w))
    · change F (e.symm 0)=p
      rw [←center,e.left_inv (src ▸ mem_univ _),hl]
    · exact fun w hw=>spec w (disk ▸ hw)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.halfspace_boundary_level_or_harmonic_disk
