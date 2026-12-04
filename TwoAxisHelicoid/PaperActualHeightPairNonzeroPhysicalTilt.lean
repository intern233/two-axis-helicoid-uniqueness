import TwoAxisHelicoid.PaperPhysicalConjugateParametrizedLineSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Filter Metric Set Function Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- At a genuine local height-pair coordinate, the true normal makes
strictly positive sine with the physical height direction. -/
theorem BlowdownRegularAtlas.physical_tilt_positive_at_actual_two_height_coordinate
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ m : RawSpatialCoordinates,
      let heights := fun q => (m ⬝ᵥ RemovableLeafPoint.cartesian q,m ⬝ᵥ h.primitive q)
      ∀ p, IsLocalHomeomorphOn heights {p} →
        0 < ‖coordinateToEuclidean (surfaceCartesianEquiv (h.normal p) ⨯₃ m)‖ := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro h m heights p coord
  obtain ⟨e,es,eq⟩ := coord p (mem_singleton _)
  let c := (heights p).1
  let t := (heights p).2
  let f := fun z : ℝ => (c,z)
  have base : f t = e p := congrFun eq p
  have ct : Continuous f := continuous_const.prodMk continuous_id
  have tg : f t∈e.target := base.symm ▸ e.map_source es
  let γ := e.symm ∘ f
  have gp : γ t=p := (congrArg e.symm base).trans (e.left_inv es)
  have cg : ContinuousAt γ t := (e.symm.continuousAt tg).comp ct.continuousAt
  have param : ∀ᶠ b in 𝓝 t, heights (γ b)=(c,b) := by
    filter_upwards [ct.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds tg)] with b hb
    exact (congrFun eq (γ b)).trans (e.right_inv hb)
  have speed := (A.true_velocity_in_conjugate_height_on_an_actual_slice finer regular xr h m γ t c cg (gp.symm ▸ coord) param).2
  rw [gp] at speed
  exact lt_of_le_of_ne (norm_nonneg _) (fun zero => by rw [←zero,zero_mul] at speed; exact zero_ne_one speed)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.physical_tilt_positive_at_actual_two_height_coordinate
