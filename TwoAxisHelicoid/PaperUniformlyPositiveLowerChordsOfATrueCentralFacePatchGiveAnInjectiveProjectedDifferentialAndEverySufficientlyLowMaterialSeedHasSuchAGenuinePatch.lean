import TwoAxisHelicoid.PaperPositiveSheetsOfEveryActualPrimaryGapLeafAdmitUniformExactHorizontalGraphDisksWithTwoSidedMultiplicativeHeightControlAtAllRegularPointsOfTheCentralFlatFace
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Lower radial chords survive differentiation along every actual straight line in a plane parameter. -/
theorem a_local_positive_lower_radial_chord_of_a_differentiable_plane_map_bounds_below_its_actual_differential
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](F:ℂ→E){z:ℂ}{m:ℝ}
    (diff:DifferentiableAt ℝ F z)(bound:∀ᶠ w in 𝓝 z,m*dist w z≤dist (F w) (F z))(v:ℂ):
    m*‖v‖≤‖fderiv ℝ F z v‖:=by
  let L:=fun t:ℝ=>z+t • v
  have l0:L 0=z:=by simp [L]
  have ld:HasDerivAt L v 0:=by simpa only [L,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have df:HasDerivAt (F ∘ L) (fderiv ℝ F z v) 0:=by
    simpa only [l0] using ((l0 ▸ diff.hasFDerivAt : HasFDerivAt F (fderiv ℝ F z) (L 0)).comp_hasDerivAt 0 ld)
  have near:∀ᶠ t in 𝓝 (0:ℝ),m*dist (L t) z≤dist (F (L t)) (F z):=(l0 ▸ ld.continuousAt.tendsto) bound
  apply le_of_tendsto_of_tendsto (f:=fun _ : ℝ=>m*‖v‖) tendsto_const_nhds df.tendsto_slope_zero_right.norm
  filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with t ht h
  have hp:0<t:=ht
  have len:dist (L t) z=t*‖v‖:=by simp [L,dist_eq_norm,abs_of_pos hp]
  rw [len,dist_eq_norm] at h
  simp only [zero_add,comp_apply,l0,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  calc m*‖v‖=t⁻¹*(m*(t*‖v‖)):=by field_simp
       _≤_:=mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)

/-- Every sufficiently low seed close to a regular point starts an actual primary patch with an invertible *differential* of the normal projection at its center. The whole embedded parameter subdisk stays on the seed's leaf. -/
theorem FirstMergerRawBlowdown.near_each_regular_face_point_every_sufficiently_low_seed_on_an_actual_positive_primary_leaf_has_a_true_disk_with_injective_centered_projected_differential
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){w:E3}(regular:w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃η>0,∃δ>0,∀y∈D.L\D.P,dist y w<η→0<H y→H y<δ→
      ∃(R:ℝ)(X:ℂ→E3),0<R ∧ X 0=y ∧ (∀z∈ball (0:ℂ) R,X z∈D.atlas.leaf y) ∧
        ContDiffAt ℝ ∞ X 0 ∧ Injective (fderiv ℝ (P ∘ X) 0):=by
  intro P H
  obtain ⟨η,R,m,B,ep,rp,rs,mp,_,charts⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks D.finer D.atlas regular (D.regular w regular) D.hits D.outside
  let δ:=m*R/128
  refine ⟨η,ep,δ,by dsimp [δ];positivity,?_⟩
  intro y yr near yp low
  obtain ⟨Q,_,own,chords,_⟩:=charts y yr.1 near
  let X:=fun t=>coordinateToEuclidean (Q.position t)
  have x0:X 0=y:=Q.center
  have ih:0 < inner ℝ y n:=by rw [real_inner_comm n y];exact yp
  have pos:∀v∈D.atlas.leaf y,0<H v:=by
    have one:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr ih.ne').resolve_right (fun neg=>ih.asymm (neg y (D.atlas.mem_leaf_self y)))
    intro v hv
    change 0 < inner ℝ n v
    rw [real_inner_comm];exact one _ hv
  have dom:closedBall (0:ℂ) R⊆ball 0 (1/4096):=closedBall_subset_ball rs
  have hr:HarmonicOnNhd (fun t=>H (X t)) (ball 0 R):=fun z hz=>(Q.harmonic z (dom (ball_subset_closedBall hz))).comp_CLM (H.comp coordinateToEuclidean)
  have sm:ContDiffAt ℝ ∞ X 0:=coordinateToEuclidean.contDiff.contDiffAt.comp 0 (Q.analytic 0 (dom (mem_closedBall_self rp.le))).contDiffAt
  have slope:=(positive_harmonic_disk_quarter_height_chords rp hr (fun z hz=>pos _ (own z (ball_subset_closedBall hz)))).2
  have small:64*H (X 0)/R≤ m/2:=by rw [x0];apply (div_le_iff₀ rp).mpr;change H y< m*R/128 at low;linarith only [low]
  have bound:∀ᶠ z in 𝓝 (0:ℂ),m/2*dist z 0≤dist ((P ∘ X) z) ((P ∘ X) 0):=by
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0<R/4 by positivity)] with z hz
    have sz:z∈closedBall (0:ℂ) (R/4):=ball_subset_closedBall hz
    have incl:closedBall (0:ℂ) (R/4)⊆closedBall 0 R:=closedBall_subset_closedBall (by linarith)
    have tri:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (X z) (X 0)
    have del:|H (X z)-H (X 0)|≤ m/2*dist z 0:=(slope 0 (mem_closedBall_self (by positivity)) z sz).trans (mul_le_mul_of_nonneg_right small dist_nonneg)
    have low: m*dist z 0≤dist (X z) (X 0):=(chords z (incl sz) 0 (mem_closedBall_self rp.le)).1
    change dist (X z) (X 0)≤dist (P (X z)) (P (X 0))+|H (X z)-H (X 0)| at tri
    change _≤dist (P (X z)) (P (X 0))
    linarith only [tri,low,del]
  refine ⟨R,X,rp,x0,fun z hz=>own _ (ball_subset_closedBall hz),sm,?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have est:=a_local_positive_lower_radial_chord_of_a_differentiable_plane_map_bounds_below_its_actual_differential (P ∘ X) (P.differentiableAt.comp 0 (sm.differentiableAt (by simp))) bound v
  change fderiv ℝ (P ∘ X) 0 v=0 at hv
  rw [hv,norm_zero] at est
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right est (half_pos mp))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_local_positive_lower_radial_chord_of_a_differentiable_plane_map_bounds_below_its_actual_differential
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.near_each_regular_face_point_every_sufficiently_low_seed_on_an_actual_positive_primary_leaf_has_a_true_disk_with_injective_centered_projected_differential

