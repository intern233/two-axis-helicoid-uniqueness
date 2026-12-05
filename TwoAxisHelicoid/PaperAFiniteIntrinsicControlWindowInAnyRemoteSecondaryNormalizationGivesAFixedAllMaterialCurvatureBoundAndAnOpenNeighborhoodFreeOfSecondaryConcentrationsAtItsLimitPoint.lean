import TwoAxisHelicoid.PaperFiniteIntrinsicCurvatureControlAtARemoteNormalizedMaterialPointForcesTrueAllSheetCurvatureControlOnOneFixedSmallerSpatialBall
import TwoAxisHelicoid.PaperAnIntrinsiclyEscapingSheetInOneBoundedSpatialWindowOfARemoteCurvatureCoreForcesATrueSecondaryCurvatureSingularityWithinAFixedLargerBallAtTheActualCoreCurvatureScale
set_option maxHeartbeats 650000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A finite intrinsically controlled window protects all original
sheets near the physical limit of its moving material center. The
secondary origin may differ from that center. -/
theorem a_fixed_intrinsic_curvature_window_at_a_moving_remote_mark_gives_actual_spatial_curvature_control_and_excludes_all_true_secondary_concentrations_in_a_fixed_neighborhood_of_its_limit {A:ℝ}(Ap:0<A):
    ∃β>0,∃H>0,∀(s:PaperSurface)(l:Ultrafilter ℕ){a c:ℕ→ℝ}(p:ℕ→s.carrier)(o:ℕ→E3){w y:E3},w≠0→
    (∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→Tendsto c (l:Filter ℕ) atTop→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 y)→
    (∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (A/c i)→κ i u≤2*c i)→
    (∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,dist (Z i u) y≤β→(c i)⁻¹*κ i u≤H) ∧
    ∀x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ),β≤dist x y := by
  obtain ⟨r,rp,H,hp,J,_,all⟩:=finite_intrinsic_curvature_control_at_a_remote_original_material_point_gives_actual_all_sheet_curvature_control_on_a_fixed_smaller_spatial_ball Ap
  refine ⟨r/2,half_pos rp,H,hp,?_⟩
  intro s l a c p o w y nz ap az grow X κ Z pw atY input
  obtain ⟨B,_,use⟩:=all s
  have near:Tendsto (fun i=>a i*B+J/c i) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,add_zero] using (az.mul_const B).add (tendsto_const_nhds.div_atTop grow)
  have room:∀ᶠ i in (l:Filter ℕ),a i*B+J/c i≤‖X i (p i)‖:=(near.eventually_lt pw.norm (norm_pos_iff.mpr nz)).mono fun _ g=>g.le
  have cap:∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,dist (Z i u) y≤r/2→(c i)⁻¹*κ i u≤H:=by
    filter_upwards [input,room,grow.eventually_gt_atTop 0,atY.eventually (ball_mem_nhds y (half_pos rp))] with i innerCap funds ci nearest
    let b:=c i*a i
    have bp:0<b:=mul_pos ci (ap i)
    let Y:=fun u:s.carrier=>b • coordinateToEuclidean (s.position u)
    let μ:=surfaceCurvatureScale (fun u=>b • s.position u)
    have scale(v:s.carrier):Y v=c i • X i v:=by simp only [Y,b,X,smul_smul]
    have length(u v:s.carrier):dist (Y u) (Y v)=c i*dist (X i u) (X i v):=by rw [scale,scale,dist_smul₀,Real.norm_of_nonneg ci.le]
    have diff(u v:s.carrier):dist (Z i u) (Z i v)=dist (Y u) (Y v):=by
      dsimp only [Z];rw [dist_smul₀,Real.norm_of_nonneg ci.le,dist_sub_right,length]
    have curve(u:s.carrier):μ u=(c i)⁻¹*κ i u:=by
      have big:=positive_surface_dilation_curvature s.regular_charts s.minimal bp 0 u
      have little:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 u
      simp only [sub_zero] at big little
      dsimp only [μ,κ];rw [big,little];dsimp only [b];field_simp [ci.ne',(ap i).ne']
    have farEnough:b*B+J≤‖Y (p i)‖:=by
      rw [scale,norm_smul,Real.norm_of_nonneg ci.le]
      have g:=mul_le_mul_of_nonneg_left funds ci.le
      rw [mul_add,mul_div_cancel₀ _ ci.ne'] at g
      simpa only [b,mul_assoc] using g
    have back(u v:s.carrier):dist (X i u) (X i v)=(c i)⁻¹*dist (Y u) (Y v):=by rw [length,←mul_assoc,inv_mul_cancel₀ ci.ne',one_mul]
    have control(u:s.carrier)(path:HasShortPhysicalPath Y (p i) u A):μ u≤2:=by
      have got:=innerCap u (by simpa only [div_eq_inv_mul] using path.of_dist_scale (inv_pos.mpr ci) back)
      rw [curve,←div_eq_inv_mul,div_le_iff₀ ci];exact got
    intro u close
    apply (curve u).symm.trans_le
    apply use b bp (p i) farEnough control u
    rw [←diff]
    change dist (Z i (p i)) y<r/2 at nearest
    have tri:=dist_triangle (Z i u) y (Z i (p i))
    rw [dist_comm y (Z i (p i))] at tri
    linarith only [tri,close,nearest]
  refine ⟨cap,?_⟩
  intro x hit
  by_contra! small
  have ev:=hit (r/2-dist x y) (sub_pos.mpr small) H
  have nope:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [ev,cap] with i ⟨u,near,high⟩ base
    simp only [inv_inv] at near
    change dist (Z i u) x<r/2-dist x y at near
    exact high.not_ge (base u ((dist_triangle (Z i u) x y).trans (by linarith only [near])))
  exact nope.exists.elim (fun _ g=>g)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_fixed_intrinsic_curvature_window_at_a_moving_remote_mark_gives_actual_spatial_curvature_control_and_excludes_all_true_secondary_concentrations_in_a_fixed_neighborhood_of_its_limit
