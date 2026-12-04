import TwoAxisHelicoid.PaperFilledLeafAllParameterTangents
import TwoAxisHelicoid.PaperOriginalSingleLeafFilledExactFlux
import TwoAxisHelicoid.PaperFilledLeafRegularEmbedding
import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- In a regular centered blowdown chart, the given filled conormal
annihilates the derivatives of the actual patch obtained from the original surface. -/
theorem BlowdownRegularAtlas.filled_exact_normal_annihilates_actual_center_patch
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ q : s.carrier,
      a j • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a j • s.position w) q ≤ B)
    {x : E3} (xr : x∈L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ p : RemovableLeafPoint (A.leaf x) S,
      ∀ hp : p.position ∈ A.leaf x,
      ∀ v : ℂ, inner ℝ (coordinateToEuclidean
        (fderiv ℝ (A.patches p.position (A.leaf_subset_regular xr hp)).position 0 v)) (h.normal p) = 0 := by
  let _ := A.intrinsicLeafTopology xr
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro h p hp v
  let q : IntrinsicBlowdownLeaf A x := ⟨p.position,hp⟩
  let P := A.patches p.position (A.leaf_subset_regular xr hp)
  obtain ⟨k,r,rp,_,src,kz,_,chart⟩ := A.intrinsicLeaf_chart_at xr q
  let γ := (@IntrinsicBlowdownLeaf.toRemovable _ _ _ _ _ A x) ∘ k.symm
  have base : k.symm 0 = q := kz ▸ k.left_inv src
  have zero : 0∈k.target := kz ▸ k.map_source src
  have cγ : ContinuousAt γ 0 := (A.regularLeaf_openEmbedding_in_removableLeaf finer regular xr).continuous.continuousAt.comp (k.symm.continuousAt zero)
  have val : γ 0=p := RemovableLeafPoint.ext (congrArg IntrinsicBlowdownLeaf.position base)
  have germ : RemovableLeafPoint.cartesian ∘ γ =ᶠ[𝓝 (0:ℂ)] P.position := by
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz
    exact congrArg surfaceCartesianEquiv (chart z hz)
  have sm := (P.analytic (0:ℂ) (mem_ball_self (by norm_num))).differentiableAt.hasFDerivAt.congr_of_eventuallyEq germ
  have law := A.filled_leaf_parameter_tangents_are_orthogonal finer regular xr h.normal h.orthogonal ℂ γ 0 _ cγ sm v
  simpa only [val] using law

/-- For a regular filled-leaf point, correctly weighted *original*
signed-normal tilts converge to its genuine geometric tilt. No choice of
orientation for the conormal is needed. -/
theorem BlowdownRegularAtlas.original_spatial_and_weighted_tilt_witness
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ q : s.carrier,
      a j • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a j • s.position w) q ≤ B)
    {x : E3} (xr : x∈L \ S) {N:E3→E3} (orig : IsGeometricUnitNormalField s.image N) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ p : RemovableLeafPoint (A.leaf x) S,
      p.position ∈ A.leaf x → ∀ m : RawSpatialCoordinates,
      let f := fun (y:E3) => ‖coordinateToEuclidean (surfaceCartesianEquiv y ⨯₃ m)‖
      ∃ q : ℕ → s.carrier,
        let Z := fun j => coordinateToEuclidean (s.position (q j))
        Tendsto (fun j => a j • Z j) (l:Filter ℕ) (𝓝 p.position) ∧
          Tendsto (fun j => (1+‖a j • Z j‖)*f (N (Z j))) (l:Filter ℕ)
            (𝓝 ((1+‖p.position‖)*f (h.normal p))) := by
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro h p hp m f
  have live := A.leaf_subset_regular xr hp
  let P := A.patches p.position live
  obtain ⟨q,b,bu,pts,lim,plane⟩ := actual_blowdown_regular_normal_witness A live orig
  let D := fderiv ℝ P.position 0
  have z0 : (0:ℂ)∈ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  have rangeD : A.tangentPlane p.position = D.range := (A.tangentPlane_eq_of_patch live P z0 P.center).symm
  have nb (v:ℂ) : inner ℝ (coordinateToEuclidean (D v)) b=0 := (plane _).mp (rangeD ▸ ⟨v,rfl⟩)
  have perp := A.filled_exact_normal_annihilates_actual_center_patch finer regular xr h p hp
  have sign := regular_plane_unit_normal_choices (T:=coordinateToEuclidean.comp D)
    (surfaceCartesianEquiv.symm.injective.comp (P.regular _ z0)) (h.unit p) bu perp nb
  have same : f b=f (h.normal p) := by
    rcases sign with sign|sign
    · rw [sign]
    · simp only [f,sign,map_neg,LinearMap.neg_apply,norm_neg]
  have cf : Continuous f := (coordinateToEuclidean.continuous.comp
    ((rawCrossContinuous.continuous.comp surfaceCartesianEquiv.continuous).clm_apply continuous_const)).norm
  refine ⟨q,pts,?_⟩
  exact same ▸ (tendsto_const_nhds.add pts.norm).mul (cf.continuousAt.tendsto.comp lim)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_exact_normal_annihilates_actual_center_patch
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.original_spatial_and_weighted_tilt_witness
