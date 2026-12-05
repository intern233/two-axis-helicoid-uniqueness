import TwoAxisHelicoid.PaperAllActualRegularPrimaryPlaquesAtAnArbitraryRegularPointHaveLocallyUniformTangentSlopeAsSmallAsPrescribedOverItsTrueTangentPlane
import TwoAxisHelicoid.PaperAHarmonicDiskWithPositiveHeightAndPhysicalLowerChordsNearAHorizontalFaceCoversAUniformProjectedDiskWithAllHeightsBoundedByEightTimesTheCenterHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace NNReal
theorem a_bilipschitz_spatial_disk_with_uniformly_small_tangent_tilt_has_a_genuine_inverse_graph_with_quantitatively_small_height_slope_on_a_uniform_projected_disk
    (Y:ℂ→E3){n:E3}(un:‖n‖=1){d R c C σ:ℝ}(dp:0<d)(dR:d<R)(cp:0<c)(Cp:0<C)(sp:0≤σ)(small:σ*C≤c/2)
    (bi:∀u∈closedBall (0:ℂ) R,∀v∈closedBall (0:ℂ) R,c*dist u v≤dist (Y u) (Y v) ∧ dist (Y u) (Y v)≤C*dist u v)
    (diff:∀z∈closedBall (0:ℂ) d,DifferentiableAt ℝ Y z)
    (tilt:∀z∈closedBall (0:ℂ) d,∀v:ℂ,|inner ℝ n (fderiv ℝ Y z v)|≤σ*‖fderiv ℝ Y z v‖):
    let P:=concentrationPlaneProjection un
    let B:=ball (P (Y 0)) (c*d/2)
    InjOn (P ∘ Y) (closedBall (0:ℂ) d) ∧ ∃T:C(B,ℂ),T ⟨P (Y 0),mem_ball_self (by positivity)⟩=0 ∧
      (∀z,T z∈ball (0:ℂ) d ∧ P (Y (T z))=z.val) ∧
      ∀u v:B,|inner ℝ n (Y (T u))-inner ℝ n (Y (T v))|≤(2*σ*C/c)*dist u.val v.val:=by
  intro P B
  let h:= (innerSL ℝ n) ∘ Y
  have sub:closedBall (0:ℂ) d⊆closedBall 0 R:=closedBall_subset_closedBall dR.le
  let Cn:ℝ≥0:=⟨C,Cp.le⟩
  have lip:LipschitzOnWith Cn Y (closedBall 0 R):=LipschitzOnWith.of_dist_le_mul fun u hu v hv=>(bi u hu v hv).2
  have der(z:ℂ)(hz:z∈closedBall (0:ℂ) d):HasFDerivAt h ((innerSL ℝ n).comp (fderiv ℝ Y z)) z:=(innerSL ℝ n).hasFDerivAt.comp z (diff z hz).hasFDerivAt
  have bound(z:ℂ)(hz:z∈closedBall (0:ℂ) d):‖fderiv ℝ h z‖≤σ*C:=by
    rw [(der z hz).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg sp Cp.le)
    intro v
    have nd:‖fderiv ℝ Y z‖≤C:=norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (isOpen_ball.mem_nhds (closedBall_subset_ball dR hz)) ball_subset_closedBall) lip
    have vv:=((fderiv ℝ Y z).le_opNorm v).trans (mul_le_mul_of_nonneg_right nd (norm_nonneg v))
    change |inner ℝ n (fderiv ℝ Y z v)|≤σ*C*‖v‖
    exact (tilt z hz v).trans ((mul_le_mul_of_nonneg_left vv sp).trans_eq (mul_assoc _ _ _).symm)
  have ht(u:ℂ)(hu:u∈closedBall (0:ℂ) d)(v:ℂ)(hv:v∈closedBall (0:ℂ) d):|h u-h v|≤(σ*C)*dist u v:=by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using (convex_closedBall (0:ℂ) d).norm_image_sub_le_of_norm_fderiv_le (fun z hz=>(der z hz).differentiableAt) bound hv hu
  let f:=P ∘ Y
  have lower(u:ℂ)(hu:u∈closedBall (0:ℂ) d)(v:ℂ)(hv:v∈closedBall (0:ℂ) d):c/2*dist u v≤dist (f u) (f v):=by
    have hh:|h u-h v|≤c/2*dist u v:=(ht u hu v hv).trans (mul_le_mul_of_nonneg_right small dist_nonneg)
    have tri:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (Y u) (Y v)
    change dist (Y u) (Y v)≤dist (f u) (f v)+|h u-h v| at tri
    linarith only [hh,tri,(bi u (sub hu) v (sub hv)).1]
  have inj:InjOn f (closedBall (0:ℂ) d):=by
    intro u hu v hv eq
    have lo:=lower u hu v hv
    rw [eq,dist_self] at lo
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right lo (half_pos cp))
  have ct:ContinuousOn f (closedBall (0:ℂ) d):=P.continuous.comp_continuousOn (lip.continuousOn.mono sub)
  have rim(z:ℂ)(hz:z∈sphere (0:ℂ) d):c*d/2≤dist (f z) (f 0):=by
    have lo:=lower z (sphere_subset_closedBall hz) 0 (mem_closedBall_self dp.le)
    rw [mem_sphere.mp hz] at lo
    linarith only [lo]
  have cover:=a_continuous_injected_disk_contains_every_point_closer_to_its_center_than_its_entire_rim f dp (show 0<c*d/2 by positivity) ct (inj.mono ball_subset_closedBall) rim
  choose g hg using fun z:B=>cover z.property
  let G:B→closedBall (0:ℂ) d:=fun z=>⟨g z,ball_subset_closedBall (hg z).1⟩
  let F:closedBall (0:ℂ) d→ℂ:=fun u=>f u
  have emb:Topology.IsEmbedding F:=((continuousOn_iff_continuous_domRestrict.mp ct).isClosedEmbedding (fun u v e=>Subtype.ext (inj u.property v.property e))).isEmbedding
  have gc:Continuous G:=emb.continuous_iff.mpr (by simpa only [Function.comp_def,F,G,(hg _).2] using (continuous_subtype_val:Continuous (Subtype.val:B→ℂ)))
  let T:C(B,ℂ):=⟨g,continuous_subtype_val.comp gc⟩
  let ctr:B:=⟨P (Y 0),mem_ball_self (by positivity)⟩
  refine ⟨inj,T,inj (ball_subset_closedBall (hg ctr).1) (mem_closedBall_self dp.le) (hg ctr).2,hg,?_⟩
  intro u v
  have lo:=lower (g u) (ball_subset_closedBall (hg u).1) (g v) (ball_subset_closedBall (hg v).1)
  rw [(hg u).2,(hg v).2] at lo
  have scale:dist (g u) (g v)≤(2/c)*dist u.val v.val:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ cp]
    linarith only [lo,mul_comm c (dist (g u) (g v))]
  exact (ht _ (ball_subset_closedBall (hg u).1) _ (ball_subset_closedBall (hg v).1)).trans ((mul_le_mul_of_nonneg_left scale (mul_nonneg sp Cp.le)).trans_eq (by ring))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bilipschitz_spatial_disk_with_uniformly_small_tangent_tilt_has_a_genuine_inverse_graph_with_quantitatively_small_height_slope_on_a_uniform_projected_disk
