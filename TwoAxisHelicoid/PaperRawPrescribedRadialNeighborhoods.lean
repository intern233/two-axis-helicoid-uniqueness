import TwoAxisHelicoid.PaperPuncturedSpatialComponents
import TwoAxisHelicoid.PaperFilledLeafCauchyAlternatives
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
open scoped ENNReal RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On every sufficiently small punctured subcomponent near a nonzero
singular point, the actual radial metric has compact intrinsic balls
of radius up to the logarithmic distance to the outer sphere. Every
center in the original small ball is allowed; its punctured neighborhood
and the outer component are chosen before any subsequent rescaling. -/
theorem raw_filled_radial_neighborhoods_with_prescribed_outer_bound
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ (x:E3) (reg:x∈L \ S),
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      let P:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ c:RemovableLeafPoint (A.leaf x) S,∀ b∈ball o ρ,∀ d:ℝ,0<d → ∃ t:ℝ,0<t ∧ t≤d ∧
        ∀ q∈connectedComponentIn (P ⁻¹' ball o ρ) c,
          let U:=puncturedSpatialComponent P (A.removableLeaf_position_immersion finer regular reg).1.continuous b t q
          let i:U→RemovableLeafPoint (A.leaf x) S:=Subtype.val
          let loc:=isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) U
          let X:U→E3:=fun p=>P (i p)-b
          ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) U,
            (∀ p v w,k.inner p v w=(‖X p‖^2)⁻¹*(localPullMetric (A.removableLeafInducedMetric finer regular reg) i loc).inner p v w) ∧
            ∀ (p:U) (R:ℝ),0≤R → ‖X p‖*Real.exp R<t → IsCompact {y|riemannianEDistOf k p y≤ENNReal.ofReal R} := by
  obtain ⟨ρ,pr,extn⟩:=raw_filled_local_component_complete_except_two_points s a shrinks finer A blowup regular hits outside so oz
  refine ⟨ρ,pr,?_⟩
  intro x reg
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let P:=@RemovableLeafPoint.position (A.leaf x) S
  have sm:= (A.removableLeaf_position_immersion finer regular reg).1
  have ind (p:RemovableLeafPoint (A.leaf x) S) (v:TangentSpace 𝓘(ℝ,ℂ) p):
      g.inner p v v=‖mvfderiv 𝓘(ℝ,ℂ) P p v‖^2:=by rw [←real_inner_self_eq_norm_sq];rfl
  try dsimp only
  intro c b hb d dp
  obtain ⟨v,w,closed⟩:=extn x reg c
  let E:Set E3:={v,w} \ {b}
  have ef:E.Finite:=((Set.finite_singleton w).insert v).subset Set.sdiff_subset
  have out:b∈Eᶜ:=fun h=>h.2 rfl
  obtain ⟨t₀,tp₀,good₀⟩:=Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hb) (ef.isClosed.isOpen_compl.mem_nhds out))
  let t:=min t₀ d
  have tp:0<t:=lt_min tp₀ dp
  have good:= (ball_subset_ball (min_le_left t₀ d)).trans good₀
  refine ⟨t,tp,min_le_right _ _,?_⟩
  intro q hq
  let K:=connectedComponentIn (P ⁻¹' ball o ρ) c
  let U:=puncturedSpatialComponent P sm.continuous b t q
  have sub:(U:Set _)⊆K:=by
    rw [show K=connectedComponentIn (P ⁻¹' ball o ρ) q from connectedComponentIn_eq hq]
    apply connectedComponentIn_mono
    intro p hp
    exact (good hp.1).1
  apply punctured_spatial_component_has_compact_radial_balls g P sm ind b t tp q
  intro u cu z hz ne cv
  have separation:z∉({v,w}:Set E3):=fun h=>(good hz).2 ⟨h,ne⟩
  obtain ⟨p,_,pp,cp⟩:=closed (fun n=>(u n).val) (fun n=>sub (u n).property) cu z (good hz).1
    (fun h=>separation (Or.inl h)) (fun h=>separation (Or.inr h)) cv
  exact ⟨p,cp,pp⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_radial_neighborhoods_with_prescribed_outer_bound
