import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

theorem regular_atlas_tangent_iff_orthogonal_to_given_normal {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x n:E3} (hx:x∈L \ S) (hn:‖n‖=1)
    (orth:∀ v∈A.tangentPlane x, ⟪coordinateToEuclidean v,n⟫_ℝ=0) :
    ∀ v:Fin 3→ℝ,v∈A.tangentPlane x ↔ ⟪coordinateToEuclidean v,n⟫_ℝ=0 := by
  let Q:=A.patches x hx
  let D:=fderiv ℝ Q.position 0
  let O:=euclideanUnitChartNormal Q.position 0
  let z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  let e:OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have eq:=A.tangentPlane_eq_of_patch hx Q z0 Q.center
  have c (v:Fin 3→ℝ): v∈D.range ↔ ⟪coordinateToEuclidean v,O⟫_ℝ=0 := by
    have t:=chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=e) (Q.regular 0 z0) (coordinateToEuclidean v)
    constructor
    · rintro ⟨u,h⟩; exact t.mp ⟨u,congrArg coordinateToEuclidean h⟩
    · intro h;obtain ⟨u,hu⟩:=t.mpr h;exact ⟨u,surfaceCartesianEquiv.symm.injective hu⟩
  let E:=coordinateToEuclidean.comp D
  have inj:Injective E:=surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 z0)
  have op (u:ℂ):⟪E u,O⟫_ℝ=0:=(c _).mp ⟨u,rfl⟩
  have orthX (u:ℂ):⟪E u,n⟫_ℝ=0:=orth _ (eq ▸ (show D u∈D.range from ⟨u,rfl⟩))
  rcases regular_plane_unit_normal_choices inj (euclideanUnitChartNormal_unit (Q.regular 0 z0)) hn op orthX with h|h
  · intro v;rw [←eq];simpa [h] using c v
  · intro v;rw [←eq];simpa [h] using c v

end
end TwoAxisHelicoid.Paper
