import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperPositiveMaterialCurvaturePrecludesFlatnessOfActualMarkedLeaf
import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A regular first-merger mark has precisely the tangent plane of the
unit sphere and lies on a nonplanar leaf of the actual raw blowdown. -/
theorem FirstMergerRawBlowdown.regular_attachment_tangent_and_nonplanar
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(regular:D.x∉D.P):
    (∀v:Fin 3→ℝ,v∈D.atlas.tangentPlane D.x ↔ inner ℝ (coordinateToEuclidean v) D.x=0) ∧
    ¬∃m:E3,‖m‖=1 ∧ ∀y∈D.atlas.leaf D.x,∀v∈D.atlas.tangentPlane y,inner ℝ (coordinateToEuclidean v) m=0:=by
  have xr:D.x∈D.L\D.P:=⟨D.supported,regular⟩
  refine ⟨?_,a_regular_marked_leaf_of_persistent_material_curvature_is_nonplanar D.atlas D.finer D.regular
    D.outside xr D.marks.attach D.converges (by norm_num:0<(1/2:ℝ)) (fun i=>(D.marks.curvature i).le)⟩
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=fun i=>a i • X (D.marks.attach i)
  obtain ⟨N,hN⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl hN
  let Q:=D.atlas.patches D.x xr
  let v0:=euclideanUnitChartNormal Q.position 0
  have cv:Tendsto Z (D.l:Filter ℕ) (𝓝 D.x):=D.converges.mono_left D.finer
  obtain ⟨σ,sg,lim⟩:=regular_seq_unit_normal_tendsto un orth D.atlas D.finer D.regular D.hits D.outside xr cv
  change Tendsto (fun i=>N (X (D.marks.attach i))) (D.l:Filter ℕ) (𝓝 (σ • v0)) at lim
  have orients:∀ᶠ i in (D.l:Filter ℕ),N (X (D.marks.attach i))=Z i ∨ N (X (D.marks.attach i))= -(Z i):=
    .of_forall fun i=>D.marks.radial i N hN
  have sign:D.x=v0 ∨ D.x= -v0:=by
    rcases D.l.eventually_or.mp orients with plus|minus
    · have eq:D.x=σ • v0:=tendsto_nhds_unique cv (lim.congr' plus)
      rcases sg with rfl|rfl
      · exact Or.inl (by simpa only [one_smul] using eq)
      · exact Or.inr (by simpa only [neg_one_smul] using eq)
    · have eq:-D.x=σ • v0:=tendsto_nhds_unique cv.neg (lim.congr' minus)
      rcases sg with rfl|rfl
      · exact Or.inr (by simpa only [one_smul,neg_neg] using congrArg Neg.neg eq)
      · exact Or.inl (by simpa only [neg_one_smul,neg_neg] using congrArg Neg.neg eq)
  have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  let e:OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  intro v
  rw [←D.atlas.tangentPlane_eq_of_patch xr Q z0 Q.center]
  have tests:=chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=e) (Q.regular 0 z0) (coordinateToEuclidean v)
  have eq:v∈(fderiv ℝ Q.position 0).range ↔ inner ℝ (coordinateToEuclidean v) v0=0:=by
    constructor
    · rintro ⟨w,hw⟩
      exact tests.mp ⟨w,congrArg coordinateToEuclidean hw⟩
    · intro h
      obtain ⟨w,hw⟩:=tests.mpr h
      exact ⟨w,surfaceCartesianEquiv.symm.injective hw⟩
  rcases sign with h|h
  · exact eq.trans (by rw [h])
  · exact eq.trans (by rw [h,inner_neg_right,neg_eq_zero])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.regular_attachment_tangent_and_nonplanar

