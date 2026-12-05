import TwoAxisHelicoid.PaperAtARemoteOriginalUnitCurvatureCoreAllSheetsInABoundedWindowHaveUniformShortPathsIfTheIntersectionOfOneFixedSpatialBallAndOneFiniteTrueIntrinsicBallHasBoundedCurvature
import TwoAxisHelicoid.PaperAtAFirstMergerAnUpperVariationalCoreCanCarryAnyPrescribedMacroscopicSpiralsAndAnArbitrarilyLargeVariationalWeightWhileItsWholeGrowingParentScaleTruePathBallStaysBelowTheVanishingCeiling
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Variational curvature control alone applies on the intersection of
the CM packing windows as soon as its weight exceeds the spatial
radius. The resulting path and complete affine barrier then hold for
every original sheet in the smaller window. -/
theorem if_the_upper_variational_weight_exceeds_the_fixed_spatial_packing_radius_every_original_sheet_in_the_smaller_window_has_a_uniform_true_short_path_and_obeys_the_full_affine_curvature_barrier {T:ℝ}(tp:0<T):
    ∃W>0,∀A>W,∃L>0,∀(s:PaperSurface)(l:Ultrafilter ℕ){a:ℕ→ℝ}(p:ℕ→s.carrier){w n:E3},w≠0→‖n‖=1→
    (∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    Tendsto o (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀M>0,∀e>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→(h i u+(A-e)/c i)*κ i u≤A)→
    (∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,‖Z i u‖≤T→HasShortPhysicalPath (X i) (p i) u (L/c i)) ∧
    ∀e>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,‖Z i u‖≤T→
       (inner ℝ (Z i u) n+A-e)*((c i)⁻¹*κ i u)≤A := by
  obtain ⟨W,wp,tests⟩:=at_a_remote_curvature_core_bounded_curvature_in_the_intersection_of_one_fixed_spatial_window_and_a_finite_true_intrinsic_window_forces_true_short_paths_to_all_original_sheets_in_the_smaller_ball (T+1) (by positivity)
  refine ⟨W,wp,?_⟩
  intro A large
  let δ:=(A-W)/2
  have dp:0<δ:=by dsimp only [δ];linarith only [large]
  let H:=A/δ
  have hp:0<H:=div_pos (wp.trans large) dp
  obtain ⟨C,J,cp,_,all⟩:=tests H hp
  refine ⟨C,cp,?_⟩
  intro s l a p w n nz un ap az X κ c o F h pw grow law
  obtain ⟨B,_,use⟩:=all s
  have near:Tendsto (fun i=>a i*B+J/c i) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,add_zero] using (az.mul_const B).add (tendsto_const_nhds.div_atTop grow)
  have room:∀ᶠ i in (l:Filter ℕ),a i*B+J/c i≤‖X i (p i)‖:=(near.eventually_lt pw.norm (norm_pos_iff.mpr nz)).mono fun _ g=>g.le
  have reach:∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,‖F i u‖≤T→HasShortPhysicalPath (X i) (p i) u (C/c i):=by
    filter_upwards [room,grow.eventually_gt_atTop 0,law (C+1) (by positivity) δ dp] with i funds ci localCap
    let b:=c i*a i
    have bp:0<b:=mul_pos ci (ap i)
    let Z:=fun u:s.carrier=>b • coordinateToEuclidean (s.position u)
    let μ:=surfaceCurvatureScale (fun u=>b • s.position u)
    have scale(v:s.carrier):Z v=c i • X i v:=by simp only [Z,b,X,smul_smul]
    have length(u v:s.carrier):dist (Z u) (Z v)=c i*dist (X i u) (X i v):=by rw [scale,scale,dist_smul₀,Real.norm_of_nonneg ci.le]
    have curve(u:s.carrier):μ u=(c i)⁻¹*κ i u:=by
      have big:=positive_surface_dilation_curvature s.regular_charts s.minimal bp 0 u
      have little:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 u
      simp only [sub_zero] at big little
      dsimp only [μ,κ]
      rw [big,little]
      dsimp only [b];field_simp [ci.ne',(ap i).ne']
    have farEnough:b*B+J≤‖Z (p i)‖:=by
      rw [scale,norm_smul,Real.norm_of_nonneg ci.le]
      have p:=mul_le_mul_of_nonneg_left funds ci.le
      rw [mul_add,mul_div_cancel₀ _ ci.ne'] at p
      simpa only [b,mul_assoc] using p
    have one:1≤μ (p i):=(curve _).symm ▸ (inv_mul_cancel₀ ci.ne').ge
    have inv(u v:s.carrier):dist (X i u) (X i v)=(c i)⁻¹*dist (Z u) (Z v):=by rw [length,←mul_assoc,inv_mul_cancel₀ ci.ne',one_mul]
    have bounded(u:s.carrier)(path:HasShortPhysicalPath Z (p i) u (C+1))(inside:dist (Z u) (Z (p i))≤W):μ u≤H:=by
      have norm:‖F i u‖≤W:=by change ‖c i • (X i u-o i)‖≤W;rwa [norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,←length]
      have hd: -W≤c i*h i u:=by
        have f:=abs_real_inner_le_norm (F i u) n
        rw [un,mul_one] at f
        change |inner ℝ (c i • (X i u-o i)) n|≤_ at f
        rw [real_inner_smul_left] at f
        exact (abs_le.mp (f.trans norm)).1
      have coeff:δ/c i≤h i u+(A-δ)/c i:=by
        apply (div_le_iff₀ ci).mpr
        rw [add_mul,div_mul_cancel₀ _ ci.ne',mul_comm (h i u)]
        dsimp only [δ];linarith only [hd]
      have var:=localCap u (by simpa only [div_eq_inv_mul] using path.of_dist_scale (inv_pos.mpr ci) inv)
      have limited:=(mul_le_mul_of_nonneg_right coeff (surfaceCurvatureScale_nonnegative (fun v=>a i • s.position v) u)).trans var
      apply (curve u).trans_le
      apply (le_div_iff₀ dp).mpr
      change δ/c i*κ i u≤A at limited
      convert limited using 1;ring
    intro u inT
    have inBall:dist (Z u) (Z (p i))<T+1:=by
      change ‖c i • (X i u-o i)‖≤T at inT
      rw [norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,←length] at inT
      linarith only [inT]
    have path:HasShortPhysicalPath Z (p i) u C:=(use b bp (p i) farEnough one bounded u inBall).1
    simpa only [div_eq_inv_mul] using path.of_dist_scale (inv_pos.mpr ci) inv
  refine ⟨reach,?_⟩
  intro e ep
  filter_upwards [reach,law C cp e ep,grow.eventually_gt_atTop 0] with i paths barrier ci u inT
  have f:=barrier u (paths u inT)
  change (inner ℝ (c i • (X i u-o i)) n+A-e)*((c i)⁻¹*κ i u)≤A
  rw [real_inner_smul_left]
  change (c i*h i u+A-e)*((c i)⁻¹*κ i u)≤A
  convert f using 1;field_simp;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_the_upper_variational_weight_exceeds_the_fixed_spatial_packing_radius_every_original_sheet_in_the_smaller_window_has_a_uniform_true_short_path_and_obeys_the_full_affine_curvature_barrier
