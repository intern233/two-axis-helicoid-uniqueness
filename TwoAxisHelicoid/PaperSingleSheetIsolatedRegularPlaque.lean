import TwoAxisHelicoid.PaperSingleSheetApproximatingPatchCoverage
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A multiplicity-one point has a genuine ambient neighborhood containing
only one compact plaque of its own leaf. This also excludes other portions
of that same leaf accumulating on the plaque from outside. -/
theorem raw_no_double_sheets_isolates_one_compact_regular_plaque_with_chord_bound
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (single:¬HasDoubleNormalSheets s N a l S L x) :
    ∃ Q:ActualRegularLimitPatch s a l L x,∃ d ρ:ℝ,0<d ∧ d<1/4096 ∧ 0<ρ ∧
      (L∩ball x ρ⊆(coordinateToEuclidean ∘ Q.position) '' closedBall (0:ℂ) d) ∧
      ((coordinateToEuclidean ∘ Q.position) '' closedBall (0:ℂ) d⊆A.leaf x) ∧
      (∀ᶠ j in (l:Filter ℕ),∀ q:s.carrier,dist (a j • coordinateToEuclidean (s.position q)) x<ρ →
        ∃ z∈ball (0:ℂ) d,Q.parameter j z=q) ∧
      ∃ c:ℝ,0<c ∧ ∀ u∈closedBall (0:ℂ) d,∀ v∈closedBall (0:ℂ) d,
        c*dist u v≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) := by
  obtain ⟨η,d₀,c,_,ep,d₀p,_,cp,_,near⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks finer A hx.2 regular hits outside
  obtain ⟨Q,_,inLeaf,chord,_⟩:=near x hx.1 (by rwa [dist_self])
  let P:=coordinateToEuclidean ∘ Q.position
  have lower (z:ℂ) (hz:z∈closedBall 0 d₀):c*‖z‖≤dist (coordinateToEuclidean (Q.position z)) x:=by
    simpa only [Q.center,dist_zero_right] using (chord z hz 0 (mem_closedBall_self d₀p.le)).1
  obtain ⟨d,ρ,dp,dd,domain,rp,covers⟩:=actual_single_sheet_patch_eventually_covers_all_nearby_points finer A.positive hx Q N continuous unit orth single d₀p cp lower
  have inside:closedBall (0:ℂ) d⊆ball 0 (1/4096):=closedBall_subset_ball domain
  have uniform:= (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp
    ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono inside)
  have cont:ContinuousOn P (closedBall 0 d):=coordinateToEuclidean.continuous.comp_continuousOn
    (Q.analytic.continuousOn.mono inside)
  have closed:IsClosed (P '' closedBall 0 d):=((isCompact_closedBall (0:ℂ) d).image_of_continuousOn cont).isClosed
  refine ⟨Q,d,ρ,dp,domain,rp,?_,?_,covers,c,cp,fun u hu v hv=>(chord u (closedBall_subset_closedBall dd hu) v (closedBall_subset_closedBall dd hv)).1⟩
  · rintro y ⟨yl,yp⟩
    rw [←closed.closure_eq,Metric.mem_closure_iff]
    intro ε eps
    let δ:=min (ε/2) ((ρ-dist y x)/2)
    have yp':dist y x<ρ:=mem_ball.mp yp
    have δp:0<δ:=lt_min (half_pos eps) (half_pos (sub_pos.mpr yp'))
    obtain ⟨j,surject,close,somePoint⟩:=(covers.and ((Metric.tendstoUniformlyOn_iff.mp uniform (ε/2) (half_pos eps)).and
      (finer (hits y yl (ball y δ) (ball_mem_nhds y δp))))).exists
    obtain ⟨q,hq⟩:=somePoint
    have nearY:dist (a j • coordinateToEuclidean (s.position q)) y<δ:=mem_ball.mp hq
    have nearX:dist (a j • coordinateToEuclidean (s.position q)) x<ρ:=by
      have t:=dist_triangle (a j • coordinateToEuclidean (s.position q)) y x
      linarith only [t,nearY,show δ≤(ρ-dist y x)/2 from min_le_right _ _,yp']
    obtain ⟨z,zi,eq⟩:=surject q nearX
    have approx:=close z (ball_subset_closedBall zi)
    change dist (P z) (coordinateToEuclidean (a j • s.position (Q.parameter j z)))<ε/2 at approx
    rw [eq,map_smul] at approx
    refine ⟨P z,⟨z,ball_subset_closedBall zi,rfl⟩,?_⟩
    rw [dist_comm y]
    exact (dist_triangle (P z) _ y).trans_lt (by linarith only [approx,nearY,show δ≤ε/2 from min_le_left _ _])
  · rintro y ⟨z,zd,rfl⟩
    exact inLeaf z (closedBall_subset_closedBall dd zd)

theorem raw_no_double_sheets_isolates_one_compact_regular_plaque
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (single:¬HasDoubleNormalSheets s N a l S L x) :
    ∃ Q:ActualRegularLimitPatch s a l L x,∃ d ρ:ℝ,0<d ∧ d<1/4096 ∧ 0<ρ ∧
      (L∩ball x ρ⊆(coordinateToEuclidean ∘ Q.position) '' closedBall (0:ℂ) d) ∧
      ((coordinateToEuclidean ∘ Q.position) '' closedBall (0:ℂ) d⊆A.leaf x) ∧
      ∀ᶠ j in (l:Filter ℕ),∀ q:s.carrier,dist (a j • coordinateToEuclidean (s.position q)) x<ρ →
        ∃ z∈ball (0:ℂ) d,Q.parameter j z=q := by
  obtain ⟨Q,d,ρ,dp,dr,rp,cover,leaf,original,_⟩:=raw_no_double_sheets_isolates_one_compact_regular_plaque_with_chord_bound finer A hx regular hits outside N continuous unit orth single
  exact ⟨Q,d,ρ,dp,dr,rp,cover,leaf,original⟩
end
end TwoAxisHelicoid.Paper
