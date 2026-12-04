import TwoAxisHelicoid.PaperWeightedTiltControlsLevelEscape
import TwoAxisHelicoid.PaperFiniteConjugateEndEscapesPhysically
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Filter Metric Set Function Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- At each specified finite endpoint of a proper horizontal line's genuine
conjugate coordinate, there are points arbitrarily near that very end of the
line at unbounded spatial radii whose spatially weighted tilt is arbitrarily small. -/
theorem BlowdownRegularAtlas.finite_end_of_true_conjugate_forces_weighted_tilt_collapse
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ m : RawSpatialCoordinates,
      let heights := fun q => (m ⬝ᵥ RemovableLeafPoint.cartesian q,m ⬝ᵥ h.primitive q)
      ∀ (T : Type) [TopologicalSpace T] [Nonempty T] (j : T → RemovableLeafPoint (A.leaf x) S) (c : ℝ),
        Continuous j → (∀ q, (heights (j q)).1 = c) → (∀ q, IsLocalHomeomorphOn heights {j q}) →
        let v := fun q => (heights (j q)).2
        IsOpenEmbedding v → Convex ℝ (range v) → IsProperMap (RemovableLeafPoint.position ∘ j) →
          ∀ b ∈ closure (range v), b ∉ range v → ∀ R ε δ : ℝ, 0<ε → 0<δ → ∃ q : T,
            |v q-b|<δ ∧ R<‖(j q).position‖ ∧
              (1+‖(j q).position‖) * ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal (j q)) ⨯₃ m)‖ < ε := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro h m heights T _ _ j c cj level reg v ve convex proper b bc miss R ε δ ep dp
  let Z := RemovableLeafPoint.position ∘ j
  obtain ⟨d,dd,out⟩ := omitted_coordinate_value_escapes_spatially Z proper v ve.continuous miss R
  let r := min d δ
  have rp : 0 < r := lt_min dd dp
  let U := v ⁻¹' ball b r
  have ou : IsOpen U := isOpen_ball.preimage ve.continuous
  have coord : IsOpenEmbedding (v ∘ (Subtype.val : U → T)) := ve.comp ou.isOpenEmbedding_subtypeVal
  have image : range (v ∘ (Subtype.val : U → T)) = range v ∩ ball b r := by
    ext t
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨mem_range_self _,q.property⟩
    · rintro ⟨⟨q,rfl⟩,inBall⟩
      exact ⟨⟨q,inBall⟩,rfl⟩
  have convexSmall : Convex ℝ (range (v ∘ (Subtype.val : U → T))) := image ▸ convex.inter (convex_ball _ _)
  have near (q : T) : q∈U ↔ |v q-b|<r := by simp only [U,mem_preimage,mem_ball,Real.dist_eq]
  obtain ⟨t,⟨w,rfl⟩,close⟩ := Metric.mem_closure_iff.mp bc r rp
  have wu : w∈U := (near w).mpr (by simpa only [Real.dist_eq,abs_sub_comm] using! close)
  let _ : Nonempty U := ⟨⟨w,wu⟩⟩
  by_contra! none
  have lower (q : U) : ε ≤ (1+‖(j q.val).position‖) *
      ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal (j q.val)) ⨯₃ m)‖ := by
    have qr := (near _).mp q.property
    exact none q.val (lt_of_lt_of_le qr (min_le_right ..)) (out q.val (lt_of_lt_of_le qr (min_le_left ..)))
  have bound := A.radial_growth_controlled_by_genuine_conjugate_on_a_level finer regular xr h m U
    (j ∘ Subtype.val) c (cj.comp continuous_subtype_val) (fun q => level q.val) (fun q => reg q.val)
    coord convexSmall ε ep lower
  apply no_local_log_growth_at_finite_coordinate_endpoint Z proper v ve.continuous bc miss rp (div_nonneg (by norm_num : 0 ≤ (4:ℝ)) ep.le)
  intro q w hq hw
  exact bound ⟨q,(near q).mpr hq⟩ ⟨w,(near w).mpr hw⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.finite_end_of_true_conjugate_forces_weighted_tilt_collapse
