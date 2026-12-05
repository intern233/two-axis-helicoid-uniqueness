import TwoAxisHelicoid.PaperEveryGrowingControlCurvatureCoreAtAnyNonzeroSingularityOfAnyUnmarkedOriginalBlowdownHasOneUniversalEquatorialReciprocalCurvatureConeOnEveryActualIntermediateRadius
import TwoAxisHelicoid.PaperASingleTrueMaterialPointWithLargePositiveHeightTimesCurvatureGivesAShortlyAccessibleOriginalDoubleCurvatureBallOfAnyPrescribedOwnRadiusEntirelyAboveTheSameHeight
import TwoAxisHelicoid.PaperAllSheetsInAnyMultipleOfTheSelectedOriginalCurvatureLengthAdmitShortPaths
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The bounded-window branch gives true successors directly on the
original surface with no change of filter. The path, curvature ratio,
and positive clearance of the entire prescribed intrinsic ball are
all controlled in the original core's units. -/
theorem on_any_unmarked_raw_blowdown_large_positive_curvature_distance_products_in_finite_windows_of_one_growing_core_give_short_true_positive_successor_pairs_with_every_prescribed_own_scale_radius
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (ap:∀i,0<a i)(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    (sing:∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V){n w:E3}
    (flat:IsFlatBlowdownPlane A n (inner ℝ w n))(nz:w≠0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∀p:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>κ i (p i)) (l:Filter ℕ) atTop→
    (∀K>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,HasShortPhysicalPath (X i) (p i) v (K/κ i (p i))→κ i v≤2*κ i (p i))→
    let d:=fun i (v:s.carrier)=>dist (X i v) (X i (p i))
    let h:=fun i (v:s.carrier)=>inner ℝ (X i v-X i (p i)) n
    (∀C>0,∃K>0,∀ᶠ i in (l:Filter ℕ),∃v:s.carrier,0≤h i v ∧ d i v*κ i (p i)≤K ∧ C<d i v*κ i v)→
    ∀H>0,∀R>0,∃L>0,∃δ>0,∀ᶠ i in (l:Filter ℕ),∃q:s.carrier,
      HasShortPhysicalPath (X i) (p i) q (L/κ i (p i)) ∧ δ*κ i (p i)≤κ i q ∧ κ i q≤2*κ i (p i) ∧
      H/κ i (p i)<h i q ∧ R<(h i q-H/κ i (p i))*κ i q ∧
      ∀v:s.carrier,HasShortPhysicalPath (X i) q v (R/κ i q)→H/κ i (p i)< h i v ∧ κ i v≤2*κ i q := by
  intro X κ p pw pc cap d h unbounded H hp R rp
  obtain ⟨γ,gp,chooseCone⟩:=every_growing_control_core_at_a_nonzero_singularity_of_any_original_raw_blowdown_controls_every_material_point_in_its_equatorial_cone_in_its_own_curvature_units
  obtain ⟨J,jp,r,op,cone⟩:=chooseCone A ap finer shr sing reg hits outside flat nz normal p pw pc cap
  let C:=1+2*J+(4*R+2*H+1)/γ
  have pos:0<(4*R+2*H+1)/γ:=by positivity
  have c₁:1<C:=by dsimp only [C];linarith only [jp,pos]
  have cj:2*J<C:=by dsimp only [C];linarith only [pos]
  have roomC:4*R+2*H+1<γ*C:=by
    have eq:γ*C=γ*(1+2*J)+(4*R+2*H+1):=by dsimp only [C];field_simp [gp.ne']
    rw [eq]
    have yes:0<γ*(1+2*J):=by positivity
    linarith only [yes]
  obtain ⟨K,kp,seeds⟩:=unbounded C (zero_lt_one.trans c₁)
  obtain ⟨L,J₀,lp,_,capture⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths (K+1) (by positivity)
  obtain ⟨B,_,use⟩:=capture s
  let M:=max L (2*R*K)
  have mp:0<M:=lp.trans_le (le_max_left _ _)
  have far:∀ᶠ i in (l:Filter ℕ),a i*B+J₀/κ i (p i)≤‖X i (p i)‖:=by
    have tiny:Tendsto (fun i=>a i*B+J₀/κ i (p i)) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,add_zero] using ((shr.mono_left finer).mul_const B).add (tendsto_const_nhds.div_atTop pc)
    exact (tiny.eventually_lt pw.norm (norm_pos_iff.mpr nz)).mono (fun _ lt=>lt.le)
  have small:Tendsto (fun i=>K/κ i (p i)) (l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop pc
  refine ⟨2*M,by positivity,K⁻¹,inv_pos.mpr kp,?_⟩
  filter_upwards [seeds,cone,far,cap (L+1) (by positivity),cap (2*M) (by positivity),pc.eventually_gt_atTop 0,small.eventually_lt_const op] with i ⟨v,above,win,high⟩ directions enough first last cp within
  let c:=κ i (p i)
  have inwin:d i v≤K/c:=(le_div_iff₀ cp).mpr win
  have near:d i v<(K+1)/c:=(lt_div_iff₀ cp).mpr (by linarith only [win])
  obtain ⟨path,ceiling⟩:=use _ (ap i) (p i) cp enough first v near
  change κ i v≤2*c at ceiling
  have distance:0<d i v:=pos_of_mul_pos_left ((zero_lt_one.trans c₁).trans high) (surfaceCurvatureScale_nonnegative _ _)
  have vp:0<κ i v:=pos_of_mul_pos_right ((zero_lt_one.trans c₁).trans high) distance.le
  have larger:J≤d i v*c:=by nlinarith only [cj,high,mul_le_mul_of_nonneg_left ceiling distance.le]
  have outside:γ*d i v<h i v:=by
    apply lt_of_not_ge
    intro bad
    have contra:=directions v larger (inwin.trans_lt within) (by rw [abs_of_nonneg above];exact bad)
    nlinarith only [contra,roomC,mul_lt_mul_of_pos_left high gp,hp,rp]
  have hcap:(H/c)*κ i v≤2*H:=by
    have mv:=mul_le_mul_of_nonneg_left ceiling ((div_pos hp cp).le)
    have eq:(H/c)*(2*c)=2*H:=by field_simp [show c≠0 from cp.ne']
    exact mv.trans_eq eq
  have margin:4*R<(h i v-H/c)*κ i v:=by nlinarith only [mul_lt_mul_of_pos_right outside vp,mul_lt_mul_of_pos_left high gp,roomC,hcap]
  have low:c≤K*κ i v:=by
    have gas:=mul_le_mul_of_nonneg_right win vp.le
    have hotter:=mul_le_mul_of_nonneg_right (c₁.le.trans high.le) cp.le
    nlinarith only [gas,hotter]
  have absheight(u:s.carrier):inner ℝ (X i u) n=inner ℝ (X i (p i)) n+h i u:=by dsimp only [h];rw [inner_sub_left];ring
  have ct:Continuous (κ i):=by
    have cur(v:s.carrier):κ i v=surfaceCurvatureScale s.position v/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 v
    simpa only [funext cur] using (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const (a i)
  have emb:IsClosedEmbedding (X i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have posMargin:0<h i v-H/c:=pos_of_mul_pos_left ((by positivity : 0<4*R).trans margin) vp.le
  obtain ⟨q,inc,short,height,ball⟩:=a_single_material_point_with_large_positive_height_curvature_product_gives_an_accessible_full_intrinsic_double_curvature_ball_above_that_height emb ct v (H:=inner ℝ (X i (p i)) n+H/c) rp flat.1 vp (by rw [absheight v];simpa only [add_sub_add_left_eq_sub] using margin)
  have step:2*R/κ i v≤(2*R*K)/c:=(div_le_div_iff₀ vp cp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left low (by positivity : 0≤2*R)])
  have join:HasShortPhysicalPath (X i) (p i) q ((2*M)/c):=by
    have same:=HasShortPhysicalPath.trans_double (path.mono ((div_le_div_iff_of_pos_right cp).mpr (le_max_left _ _))) (short.mono (step.trans ((div_le_div_iff_of_pos_right cp).mpr (le_max_right _ _))))
    simpa only [mul_div_assoc] using same
  rw [absheight q,absheight v] at height
  have aboveQ:(h i v-H/c)/2<h i q-H/c:=by linarith only [height]
  have qpos:=vp.trans_le inc
  refine ⟨q,join,?_,last q join,by linarith only [aboveQ,posMargin],?_,?_⟩
  · rw [←div_eq_inv_mul,div_le_iff₀ kp]
    exact low.trans_eq (mul_comm _ _) |>.trans (mul_le_mul_of_nonneg_right inc kp.le)
  · nlinarith only [mul_lt_mul_of_pos_right aboveQ qpos,mul_le_mul_of_nonneg_left inc posMargin.le,margin,rp]
  · intro y next
    obtain ⟨pos,bound⟩:=ball y next
    rw [absheight y] at pos
    exact ⟨by linarith only [pos],bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_unmarked_raw_blowdown_large_positive_curvature_distance_products_in_finite_windows_of_one_growing_core_give_short_true_positive_successor_pairs_with_every_prescribed_own_scale_radius
