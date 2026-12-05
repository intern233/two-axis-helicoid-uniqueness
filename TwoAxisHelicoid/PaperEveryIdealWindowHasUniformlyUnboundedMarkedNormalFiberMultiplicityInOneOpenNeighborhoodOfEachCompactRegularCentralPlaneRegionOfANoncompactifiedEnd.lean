import TwoAxisHelicoid.PaperMarkedAreaConcentrationAtOneRegularBlowdownPointGivesUniformlyUnboundedLabelledMultiplicityOnEveryNearbyMovingExactNormalFiber
import TwoAxisHelicoid.PaperEveryIdealAngleSeesGivenFlatCentralPlane
import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
import TwoAxisHelicoid.PaperIdealAngleComponentControl
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- The same exact moving normal line carries arbitrarily many heights of
each prescribed end window. The open spatial neighborhood is independent of
the desired multiplicity. -/
theorem each_ideal_window_has_uniformly_unbounded_original_normal_fiber_multiplicity_in_one_neighborhood_of_every_compact_regular_central_plane_piece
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
    (u:RoundEndIdealCircle r)(V:Set ℂ)(around:V∈𝓝 (u:ℂ)){ε:ℝ}(ep:0<ε):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃O:Set E3,IsOpen O ∧ K⊆O ∧ ∀k:ℕ,∀ᶠ i in (l:Filter ℕ),∀y∈O,
      ∃F:Finset ℝ,F.card=k ∧ ∀b∈F,|b|<ε ∧ ∃q:s.carrier,X i q=y+b • m ∧ j q∈d.source ∧ d (j q)∈V:=by
  classical
  intro X
  let T:=fun H:Set ℂ=>{q:s.carrier|j q∈d.source ∧ d (j q)∈H}
  let G:=fun i (y:E3)(k:ℕ)=>∃F:Finset ℝ,F.card=k ∧ ∀b∈F,|b|<ε ∧ ∃q:s.carrier,X i q=y+b • m ∧ q∈T V
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨W,op,inW,nearNormals⟩:=compact_regular_flat_level_controls_every_original_normal s (hs.symm ▸ normal) finer A regular hits outside flat compact plane (by norm_num:(0:ℝ)<1/4)
  have localCount(x:K):∃δ>0,∀k:ℕ,∀ᶠ i in (l:Filter ℕ),∀y∈ball x.val δ,G i y k:=by
    obtain ⟨level,free⟩:=plane _ x.property
    have nz:x.val≠0:=fun e=>free (e ▸ origin)
    obtain ⟨W₁,near,B,bound⟩:=regular x.val free
    have reg:∃V∈𝓝 x.val,∃b:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤b:=⟨W₁,near,B,finer bound⟩
    obtain ⟨v,vp,inc⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds (inW x.property))
    have normalNear:=nearNormals.mono fun i h p (pc:dist (X i p) x.val<v)=>h p (inc (mem_ball.mpr pc))
    obtain ⟨t,tp,move⟩:=actual_collar_has_ideal_component_control s hs j jp normal hS d atlas core rp target atR A.positive (shr.mono_left finer) nz reg (u:ℂ)
    obtain ⟨U,nearU,transport⟩:=move V around
    have mass:=every_ideal_window_has_area_at_every_given_central_plane_point s hs normal hS j jp d rp rr atlas target cofinal core atR finer shr A origin blowup regular hits outside flat level u U nearU
    exact marked_concentration_forces_uniform_multiplicity_on_all_nearby_normal_fibers s A.positive (T U) (T V) mass tp transport reg _ nc un orth m flat.1 ⟨v,vp,normalNear⟩ ε ep
  choose δ dp uniform using localCount
  let W':=fun x:K=>ball x.val (δ x)
  obtain ⟨F,cover⟩:=compact.elim_finite_subcover W' (fun _=>isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (dp _)⟩)
  refine ⟨⋃x∈F,W' x,isOpen_iUnion fun x=>isOpen_iUnion fun _=>isOpen_ball,cover,?_⟩
  intro k
  filter_upwards [(eventually_all_finset F).mpr (fun x _=>uniform x k)] with i all
  intro y hy
  obtain ⟨x,hx,hit⟩:=mem_iUnion₂.mp hy
  exact all x hx y hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_ideal_window_has_uniformly_unbounded_original_normal_fiber_multiplicity_in_one_neighborhood_of_every_compact_regular_central_plane_piece
