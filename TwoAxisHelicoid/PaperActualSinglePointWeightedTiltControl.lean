import TwoAxisHelicoid.PaperOriginalGaussTiltAtFilledRegularPoint
import TwoAxisHelicoid.PaperPhysicalSingleSignedNormal
import TwoAxisHelicoid.PaperNoncompactifiableIsolatedBlowdownPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

set_option maxHeartbeats 270000

/-- Every sufficiently close point of the original rescaled surface has
the genuine filled-leaf weighted tilt, uniformly to any requested accuracy. -/
theorem BlowdownRegularAtlas.uniform_original_weighted_tilt_at_single_point
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (xr:x∈L \ S)
    (regular:∀ y∉S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:E3→E3} (orig:IsGeometricUnitNormalField s.image N) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ p : RemovableLeafPoint (A.leaf x) S,
      p.position ∈ A.leaf x →
      let X := fun q => coordinateToEuclidean (s.position q)
      ¬HasDoubleNormalSheets s (N ∘ X) a l S L p.position →
      ∀ m : RawSpatialCoordinates,
        let W := fun (y n:E3) => (1+‖y‖)*‖coordinateToEuclidean (surfaceCartesianEquiv n ⨯₃ m)‖
        ∀ ε>0, ∃ r>0, ∀ᶠ j in (l:Filter ℕ), ∀ q:s.carrier, dist (a j • X q) p.position<r →
          |W (a j • X q) (N (X q)) - W p.position (h.normal p)| < ε := by
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro h p hp X single m W
  obtain ⟨nc,un,ort⟩ := original_geometric_normal_in_physical_chart s (M:=s.image) rfl orig
  have pr := A.leaf_subset_regular xr hp
  obtain ⟨b,bs,_,conv⟩ := A.single_leaf_signed_normal_limit finer regular hits outside pr
    (N ∘ X) nc un ort single (N ∘ X) nc un ort
  have ct : Continuous (fun v:E3 => ‖coordinateToEuclidean (surfaceCartesianEquiv v ⨯₃ m)‖) :=
    (coordinateToEuclidean.continuous.comp
    ((rawCrossContinuous.continuous.comp surfaceCartesianEquiv.continuous).clm_apply continuous_const)).norm
  have cw : Continuous (Function.uncurry W) :=
    (continuous_const.add continuous_fst.norm).mul (ct.comp continuous_snd)
  let P := A.patches p.position pr
  have z0 : (0:ℂ)∈ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  let O := euclideanUnitChartNormal P.position 0
  let D := fderiv ℝ P.position 0
  have reg := P.regular _ z0
  have o (v:ℂ) : inner ℝ (coordinateToEuclidean (D v)) O=0 :=
    (chartEuclideanTangent_iff_unitNormal (F:=P.position) (e:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph)
      reg (coordinateToEuclidean (D v))).mp ⟨v,rfl⟩
  have perp := A.filled_exact_normal_annihilates_actual_center_patch finer regular xr h p hp
  have hs := regular_plane_unit_normal_choices (T:=coordinateToEuclidean.comp D)
    (surfaceCartesianEquiv.symm.injective.comp reg) (euclideanUnitChartNormal_unit reg) (h.unit p) o perp
  have neg (d y:E3) : W y (-d)=W y d := by simp only [W,map_neg,LinearMap.neg_apply,norm_neg]
  have same (d:E3) (sgn:d=O ∨ d= -O) : W p.position d = W p.position O := by
    rcases sgn with eq|eq
    · rw [eq]
    · rw [eq,neg]
  have eq : W p.position b = W p.position (h.normal p) := (same b bs).trans (same _ hs).symm
  intro ε ep
  obtain ⟨d,dp,bounds⟩ := Metric.continuousAt_iff.mp (cw.continuousAt (x:=(p.position,b))) ε ep
  obtain ⟨r,rp,filt⟩ := conv d dp
  refine ⟨min d r,lt_min dp rp,?_⟩
  filter_upwards [filt] with j all q near
  have nd := all q (lt_of_lt_of_le near (min_le_right ..))
  have pair : dist (a j • X q,N (X q)) (p.position,b)<d := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨lt_of_lt_of_le near (min_le_left ..),nd⟩
  rw [←eq]
  have bound := @bounds (a j • X q,N (X q)) pair
  simpa only [Function.uncurry_apply_pair,Real.dist_eq] using bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.uniform_original_weighted_tilt_at_single_point
