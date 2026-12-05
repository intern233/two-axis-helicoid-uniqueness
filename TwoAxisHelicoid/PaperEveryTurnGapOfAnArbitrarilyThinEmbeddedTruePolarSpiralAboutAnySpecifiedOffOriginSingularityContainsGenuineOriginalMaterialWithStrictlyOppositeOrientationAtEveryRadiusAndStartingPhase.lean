import TwoAxisHelicoid.PaperAtEachNonzeroSingularityOfASpecifiedUnmarkedFlatBlowdownEveryActualCompactAnnularRectangleHasAnEmbeddedOriginalSpiralWithUniformCurvatureAndNormalControlThroughItsEntireInterturnBand
import TwoAxisHelicoid.PaperTwoDistinctNormalFiberCrossingsOnOneOrientedOriginalSheetTrapAnActualOppositelyOrientedSheetInTheirOpenTransverseHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold ContDiff
theorem on_every_radius_and_at_every_starting_phase_of_an_arbitrarily_long_embedded_original_spiral_an_oppositely_oriented_material_point_lies_strictly_between_its_next_two_turns
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n o:E3}(so:o∈S)(nz:o≠0)(flat:IsFlatBlowdownPlane A n (inner ℝ o n))
    {lo hi:ℝ}(lp:0<lo)(lh:lo≤hi)(small:hi<‖o‖)(B:ℝ){ε:ℝ}(ep:0<ε):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let J:=concentrationPlaneInclusion flat.1
    let D:=Icc lo hi ×ˢ Icc 0 B
    let E:=Icc lo hi ×ˢ Icc 0 (B-1)
    let Y:=fun z:ℝ×ℝ=>o+J (z.1 • orientationRay (z.2:OrientationCircle))
    let ν:=fun p:s.carrier=>inner ℝ n (N (coordinateToEuclidean (s.position p)))
    ∀ᶠ i in (l:Filter ℕ),∃G:ℝ×ℝ→s.carrier,
      let H:=fun z=>inner ℝ (Z i (G z)-o) n
      IsEmbedding (fun z:D=>G z.val) ∧
      (∀z∈D, |H z|<ε ∧ ν (G z)≠0 ∧ Z i (G z)=Y z+H z • n) ∧
      ((∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z)) ∧
      ∀z∈E,∃w:s.carrier,∃e∈Ioo (min (H z) (H (z.1,z.2+1))) (max (H z) (H (z.1,z.2+1))),
        Z i w=Y z+e • n ∧ ν (G z)*ν w<0 ∧ surfaceCurvatureScale s.position w<ε*a i:=by
  intro Z J D E Y ν
  let ε₀:=min ε 1
  obtain ⟨δ,dp,all⟩:=every_nonzero_singularity_in_one_true_flat_level_supports_an_embedded_original_polar_spiral_with_small_curvature_and_nearly_polar_normals_on_its_entire_material_band s normal finer sh A blow regular hits outside so nz flat lp lh small B (lt_min ep zero_lt_one)
  filter_upwards [all] with i result
  obtain ⟨G,emb,track,order,cap⟩:=result
  let H:=fun z=>inner ℝ (Z i (G z)-o) n
  have good(z:ℝ×ℝ)(zd:z∈D):|H z| < min δ ε₀ ∧ ν (G z)≠0 ∧ Z i (G z)=Y z+H z • n:=track z zd
  have gc:ContinuousOn G D:=continuousOn_iff_continuous_domRestrict.mpr emb.continuous
  have cx:Continuous (coordinateToEuclidean ∘ s.position):=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have nc:Continuous (N ∘ coordinateToEuclidean ∘ s.position):=normal.continuous.comp_continuous cx (fun p=>⟨p,rfl⟩)
  have ac:Continuous ν:=continuous_const.inner nc
  have pc:ContinuousOn (ν ∘ G) D:=ac.comp_continuousOn gc
  have sig(z u:ℝ×ℝ)(zd:z∈D)(ud:u∈D):0<ν (G z)*ν (G u):=by
    rcases lt_or_gt_of_ne (good z zd).2.1 with ng|ps
    · apply mul_pos_of_neg_of_neg ng
      by_contra! bad
      obtain ⟨w,wd,eq⟩:=(isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value zd ud pc (show (0:ℝ)∈Icc (ν (G z)) (ν (G u)) from ⟨ng.le,bad⟩)
      exact (good w wd).2.1 eq
    · apply mul_pos ps
      by_contra! bad
      obtain ⟨w,wd,eq⟩:=(isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value ud zd pc (show (0:ℝ)∈Icc (ν (G u)) (ν (G z)) from ⟨bad,ps.le⟩)
      exact (good w wd).2.1 eq
  refine ⟨G,emb,fun z zd=>⟨(good z zd).1.trans_le ((min_le_right _ _).trans (min_le_left ε 1)),(good z zd).2⟩,order,?_⟩
  intro z ze
  let u:ℝ×ℝ:=(z.1,z.2+1)
  have zd:z∈D:=⟨ze.1,ze.2.1,by linarith only [ze.2.2]⟩
  have ud:u∈D:=⟨ze.1,by dsimp [u];linarith only [ze.2.1],by dsimp [u];linarith only [ze.2.2]⟩
  have yy:Y u=Y z:=by change o+J (z.1 • orientationRay ((z.2+1:ℝ):OrientationCircle))=_;rw [AddCircle.coe_add_period]
  have diff:H z≠H u:=by rcases order with h|h;exact (h z ze).ne;exact (h z ze).ne'
  have right:Z i (G u)=Y z+H u • n:=yy ▸ (good u ud).2.2
  have between(w:s.carrier)(e:ℝ)(he:e∈Ioo (min (H z) (H u)) (max (H z) (H u)))(hit:Z i w=Y z+e • n):dist (Z i w) (Y z)<δ:=by
    have zp:=abs_lt.mp ((good z zd).1.trans_le (min_le_left _ _))
    have up:=abs_lt.mp ((good u ud).1.trans_le (min_le_left _ _))
    have bound:|e|<δ:=abs_lt.mpr ⟨(lt_min zp.1 up.1).trans he.1,he.2.trans (max_lt zp.2 up.2)⟩
    rw [hit,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,flat.1,mul_one]
    exact bound
  have trans(w:s.carrier)(e:ℝ)(he:e∈Ioo (min (H z) (H u)) (max (H z) (H u)))(hit:Z i w=Y z+e • n):ν w≠0:=by
    let m:=N (coordinateToEuclidean (s.position w))
    intro zero
    have orth:inner ℝ m n=0:=(real_inner_comm _ _).trans zero
    have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,flat.1];norm_num
    rcases (cap z zd w (between w e he hit)).2 with a|b
    · have h:=abs_real_inner_le_norm (m-n) n
      rw [inner_sub_left,orth,nn,flat.1,mul_one] at h
      norm_num at h
      exact ((show ‖m-n‖<ε₀ from a).trans_le (min_le_right _ _)).not_ge h
    · have h:=abs_real_inner_le_norm (m+n) n
      rw [inner_add_left,orth,nn,flat.1,mul_one] at h
      norm_num at h
      exact ((show ‖m+n‖<ε₀ from b).trans_le (min_le_right _ _)).not_ge h
  obtain ⟨w,e,eb,hit,opp⟩:=two_distinct_material_hits_in_one_transverse_normal_fiber_with_the_same_orientation_force_an_oppositely_oriented_hit_strictly_between_their_actual_heights s normal (A.positive i) diff (good z zd).2.2 right (sig z u zd ud) trans
  exact ⟨w,e,eb,hit,opp,(cap z zd w (between w e eb hit)).1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (A.positive i).le)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_radius_and_at_every_starting_phase_of_an_arbitrarily_long_embedded_original_spiral_an_oppositely_oriented_material_point_lies_strictly_between_its_next_two_turns
