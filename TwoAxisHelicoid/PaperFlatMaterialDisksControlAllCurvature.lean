import TwoAxisHelicoid.PaperTwoFlatDisksForceSeparateComponents
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Two genuine material disks of fixed radius collapsing onto a plane control the
curvature of every original sheet near the limiting center, including unmarked sheets. -/
theorem raw_flat_material_disks_control_all_nearby_curvature
    (s:PaperSurface) {a:ℕ→ℝ} (pos:∀i,0<a i) (shrinks:Tendsto a atTop (𝓝 0))
    {x n:E3} (xn:x≠0) {unit:‖n‖=1} {c:ℕ→E3} (center:Tendsto c atTop (𝓝 x))
    {ε:ℕ→ℝ} (width:Tendsto ε atTop (𝓝 0)) {r₀:ℝ} (rad:0<r₀) {k:ℕ→ℕ}
    (disks:∀ᶠ j in atTop,Nonempty (PhysicalPlanarDiskFamily (fun q=>a j • coordinateToEuclidean (s.position q))
      (c j) unit r₀ (ε j) (k j+2))):
    ∃δ>0,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<δ→
      surfaceCurvatureScale (fun t=>a j • s.position t) p≤B:=by
  obtain ⟨h,A,hp,hs,ap,est⟩:=paper_unconditional_two_near_sheets_estimate
  have Apos:0<A:=by linarith
  obtain ⟨B,bp,cut⟩:=paper_dilated_transverse_ball_disks s
  let R:=min (‖x‖/2) (r₀/4)
  have rp:0<R:=lt_min (by positivity) (by positivity)
  have rd:R≤‖x‖/2:=min_le_left _ _
  have rr:R≤r₀/4:=min_le_right _ _
  let r:=R/(4*A)
  have small:0<r:=by dsimp [r];positivity
  have ar:A*r=R/4:=by dsimp [r];field_simp [Apos.ne']
  have rsmall:r≤R/4:=by rw [←ar];nlinarith [mul_nonneg (sub_nonneg.mpr ap.le) small.le]
  have hr:h*r≤r:=by nlinarith [mul_nonneg (sub_nonneg.mpr (show h≤1 by linarith)) small.le]
  have dr:=center.dist (tendsto_const_nhds (x:=x))
  simp only [dist_self] at dr
  have delta:0<h*r:=mul_pos hp small
  have narrow:∀ᶠ j in atTop, ε j + dist (c j) x<h*r:=(show Tendsto (fun j=>ε j+dist (c j) x) atTop (𝓝 0) by simpa only [add_zero] using width.add dr).eventually (gt_mem_nhds delta)
  have bound:∀ᶠ j in atTop,a j*B<‖x‖/4:=by
    filter_upwards [shrinks.eventually (gt_mem_nhds (show 0<‖x‖/4/B from div_pos (div_pos (norm_pos_iff.mpr xn) (by norm_num)) bp))] with j hj
    exact (lt_div_iff₀ bp).mp hj
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  refine ⟨h*r,delta,r⁻¹,?_⟩
  filter_upwards [bound,disks,narrow,dr.eventually (gt_mem_nhds (show 0<r₀/4 by positivity))] with j far family tight close
  obtain ⟨F⟩:=family
  intro p pl
  let Y:=fun q=>a j • s.position q
  let X:=coordinateToEuclidean ∘ Y
  have xeq:X=fun q=>a j • coordinateToEuclidean (s.position q):=by funext q;exact map_smul _ _ _
  obtain ⟨t,ts,ct⟩:=cut (a j) (pos j) (R/8) (by positivity) x (by linarith)
  have cutT:TransverseDiskCutAt Y x t:=by unfold TransverseDiskCutAt;change (_ ∧ _);rw [show coordinateToEuclidean ∘ Y=X from rfl,xeq];exact ct
  obtain ⟨q,near,miss⟩:=F.nearby_point_in_other_component rad tight (show h*r≤t by linarith [ts.1]) (show t+dist (c j) x<r₀ by linarith [ts.2]) p
  have nearP:X p∈ball x (h*r):=xeq ▸ pl
  have nearQ:X q∈ball x (h*r):=xeq ▸ near
  have m:q∉connectedComponentIn (X ⁻¹' ball x t) p:=by rwa [xeq]
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a j) (pos j).ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀w,RegularImmersionChart Y (chartAt ℂ w):=fun w=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (pos j) 0
  have minimal:∀w,coordinateMeanCurvature (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w)=0:=fun w=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation (pos j).ne' 0 (s.minimal w)
  exact est emb reg minimal small (show A*r<t by rw [ar];linarith [ts.1]) cutT nearP nearQ m
    (fun w _=>PathConnectedSpace.joined q w) (fun d hd=>by
      have triangle:‖x‖≤‖d‖+dist d x:=by have u:=dist_triangle x d 0;simpa [dist_comm x d,add_comm] using u
      obtain ⟨v,vs,cv⟩:=cut (a j) (pos j) (r/2) (by positivity) d (by linarith [mem_ball.mp hd])
      refine ⟨v,⟨by linarith [vs.1],by linarith [vs.2]⟩,?_⟩
      unfold TransverseDiskCutAt;change (_ ∧ _);rw [show coordinateToEuclidean ∘ Y=X from rfl,xeq];exact cv)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_flat_material_disks_control_all_nearby_curvature
