import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.PaperEveryRegularPointOfAFlatLevelHasControlledExactOriginalSheetsAcrossAnyCompactPlanarPieceInOnePhysicalWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold ContDiff

theorem every_regular_point_of_a_true_flat_level_has_actual_material_in_its_exact_normal_fiber_at_arbitrarily_small_heights
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A n c){x:E3}(level:inner ℝ x n=c)(free:x∉S):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∀ε>0,∀ᶠ i in (l:Filter ℕ),∃p:s.carrier,∃b:ℝ,|b|<ε ∧ X i p=x+b • n:=by
  intro X ε ep
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨U,op,xU,window⟩:=each_regular_point_of_a_flat_blowdown_plane_has_a_physical_window_carrying_uniform_true_graphs_from_any_seed_on_any_compact_planar_piece s _ nc nu orth finer A regular hits outside flat x level free
  obtain ⟨r,rp,incl⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds xU)
  let K:=closedBall x (r/2) ∩ {z:E3|inner ℝ z n=c}
  have comp:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have sub:K⊆U:=fun _ hz=>incl (mem_ball.mpr ((mem_closedBall.mp hz.1).trans_lt (half_lt_self rp)))
  have xin:x∈K:=⟨mem_closedBall_self (half_pos rp).le,level⟩
  obtain ⟨d,dp,ext⟩:=window K comp sub (fun _ hz=>hz.2) ε ep
  let h:=fun y:E3=>inner ℝ (y-x) n
  let w:=fun y:E3=>y-h y • n
  have h0:h x=0:=by simp [h]
  have w0:w x=x:=by simp [w,h0]
  have hc:Continuous h:=(continuous_id.sub continuous_const).inner continuous_const
  have wc:Continuous w:=continuous_id.sub (hc.smul continuous_const)
  let V:=w ⁻¹' ball x (r/2) ∩ h ⁻¹' Ioo (-d) d
  have near:V∈𝓝 x:=inter_mem
    (wc.continuousAt.preimage_mem_nhds (show ball x (r/2)∈𝓝 (w x) by rw [w0];exact ball_mem_nhds x (half_pos rp)))
    (hc.continuousAt.preimage_mem_nhds (show Ioo (-d) d∈𝓝 (h x) by rw [h0];exact Ioo_mem_nhds (by linarith) dp))
  filter_upwards [ext,finer (hits x (flat.2.1 level) V near)] with i graphs mark
  obtain ⟨p,hp⟩:=mark
  let y:=X i p
  change y∈V at hp
  have hw:w y∈K:=by
    refine ⟨ball_subset_closedBall hp.1,?_⟩
    change inner ℝ (y-h y • n) n=c
    have proj:inner ℝ (h y • n) n=h y:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
    rw [inner_sub_left,proj]
    change inner ℝ y n-inner ℝ (y-x) n=c
    rw [inner_sub_left,level];ring
  have seed:w y+h y • n ∈range (X i):=⟨p,by simp [w,y]⟩
  obtain ⟨g,_,_,all⟩:=graphs _ hw _ (abs_lt.mpr hp.2) seed
  obtain ⟨q,hit⟩:=(all x xin).2
  exact ⟨q,g x,(all x xin).1,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_point_of_a_true_flat_level_has_actual_material_in_its_exact_normal_fiber_at_arbitrarily_small_heights
