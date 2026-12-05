import TwoAxisHelicoid.PaperEveryIdealWindowHasUniformlyUnboundedMarkedNormalFiberMultiplicityInOneOpenNeighborhoodOfEachCompactRegularCentralPlaneRegionOfANoncompactifiedEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- The neighborhood works simultaneously for all ideal angles, and the
index threshold for each multiplicity works over the whole neighborhood
and the whole ideal circle. Both centers may move with the index. -/
theorem all_moving_ideal_angles_have_unbounded_multiplicity_on_all_moving_original_normal_fibers_near_a_regular_compact_central_plane_piece
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (j:s.carrier≃ₜM) (jp:∀q,(j q).val=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r) (rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ) (atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (origin:(0:E3)∈P)
    (blowup:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V) {m:E3}(flat:IsFlatBlowdownPlane A m 0)
    (K:Set E3)(compact:IsCompact K)(plane:∀x∈K,inner ℝ x m=0 ∧ x∉P)

    {ε η:ℝ}(ep:0<ε)(hp:0<η):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃O:Set E3,IsOpen O ∧ K⊆O ∧ ∀k:ℕ,∀ᶠ i in (l:Filter ℕ),∀y∈O,∀u:RoundEndIdealCircle r,
      ∃F:Finset ℝ,F.card=k ∧ ∀b∈F,|b|<ε ∧ ∃q:s.carrier,X i q=y+b • m ∧ j q∈d.source ∧ dist (d (j q)) (u:ℂ)<η:=by
  classical
  intro X
  let I:=RoundEndIdealCircle r
  let C:Set ℂ:={z|‖z‖=r}
  have compactCircle:IsCompact C:=by simpa only [C,sphere,dist_zero_right] using isCompact_sphere (0:ℂ) r
  let V:=fun u:I=>ball (u:ℂ) (η/2)
  obtain ⟨F,cover⟩:=compactCircle.elim_finite_subcover V (fun _=>isOpen_ball) (by
    intro u hu
    exact mem_iUnion.mpr ⟨⟨u,hu⟩,mem_ball_self (half_pos hp)⟩)
  choose O op incl count using fun u:I=>each_ideal_window_has_uniformly_unbounded_original_normal_fiber_multiplicity_in_one_neighborhood_of_every_compact_regular_central_plane_piece s hs normal hS j jp d rp rr atlas target cofinal core atR finer shr A origin blowup regular hits outside flat K compact plane u (V u) (ball_mem_nhds _ (half_pos hp)) ep
  let U:=⋂u:F,O u
  have openU:IsOpen U:=isOpen_iInter_of_finite fun _=>op _
  have inU:K⊆U:=fun x xk=>mem_iInter.mpr fun u=>incl u xk
  refine ⟨U,openU,inU,?_⟩
  intro k
  filter_upwards [(eventually_all_finset F).mpr (fun u _=>count u k)] with i all
  intro y hy u
  obtain ⟨v,hv,near⟩:=mem_iUnion₂.mp (cover u.property)
  obtain ⟨E,ec,points⟩:=all v hv y (mem_iInter.mp hy (⟨v,hv⟩:F))
  refine ⟨E,ec,?_⟩
  intro b hb
  obtain ⟨size,q,exactPos,src,label⟩:=points b hb
  refine ⟨size,q,exactPos,src,?_⟩
  have h1:dist (d (j q)) (v:ℂ)<η/2:=mem_ball.mp label
  have h2:dist (u:ℂ) (v:ℂ)<η/2:=mem_ball.mp near
  linarith only [h1,h2,dist_triangle_right (d (j q)) (u:ℂ) (v:ℂ)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_moving_ideal_angles_have_unbounded_multiplicity_on_all_moving_original_normal_fibers_near_a_regular_compact_central_plane_piece
