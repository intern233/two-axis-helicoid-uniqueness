import TwoAxisHelicoid.PaperEveryPositivePrimaryGapLeafOverARegularFarCircleSurroundingATrueCentralSingularityCarriesTwoStrictlyInterleavedInfiniteSpiralsExtendingJointlyToAllExteriorRadii
import TwoAxisHelicoid.PaperTwoFamiliesOfMatchingStrictlyInterleavedRadialTurnsUnrollIntoTwoJointContinuousOrderedGraphsOnTheWholeClosedLogarithmicQuadrant
import TwoAxisHelicoid.PaperOrdinaryLogQuadrantCoordinates
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem each_actual_positive_primary_gap_leaf_contains_two_physical_logarithmic_quadrants_with_the_exact_exponential_projection_strict_consecutive_height_interleaving_and_square_root_growth
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b)(T:ℝ){δ:ℝ}(δp:0<δ):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧ ∃Y Z:C(ℂ,E3),
      (∀z,Y z∈D.atlas.leaf x ∧ Z z∈D.atlas.leaf x) ∧ ∀z:ℂ,0≤z.re → 0≤z.im/k →
        P (Y z)=Complex.exp z*(R:ℂ) ∧ P (Z z)=Complex.exp z*(R:ℂ) ∧
        0<h (Y (z+(k:ℂ)*I)) ∧ h (Y (z+(k:ℂ)*I))<h (Z z) ∧ h (Z z)<h (Y z) ∧ h (Y z)<δ*R*Real.exp (z.re/2) := by
  intro P h
  obtain ⟨R,large,G,Q,all,edge,_⟩:=each_genuine_positive_gap_leaf_carries_two_whole_interleaved_descending_spirals_at_arbitrarily_large_starting_radii_extending_jointly_to_every_exterior_radius_and_converging_to_the_plane_on_every_bounded_radial_window D flat normal ws nz wh xr xp gap T δp
  obtain ⟨θ,sign,F,H,graphs⟩:=unrolling_two_coherently_matched_families_of_strictly_interleaved_radial_turns_produces_two_joint_true_graphs_on_the_whole_closed_logarithmic_quadrant (L:=D.atlas.leaf x) P h R δ G Q all edge
  let k:=2*Real.pi*θ
  have mag:|k|=2*Real.pi:=by
    dsimp only [k]
    rw [abs_mul,abs_of_pos (by positivity:0<2*Real.pi),show |θ|=1 by rcases sign with rfl|rfl <;> norm_num,mul_one]
  have kn:k≠0:=by intro e;rw [e,abs_zero] at mag;linarith only [Real.pi_pos,mag]
  let c:=closedLogQuadrantCoordinates k
  let Y:=F.comp ⟨c,closedLogQuadrantCoordinates_continuous k⟩
  let Z:=H.comp ⟨c,closedLogQuadrantCoordinates_continuous k⟩
  refine ⟨R,large,k,mag,Y,Z,fun z=>⟨(graphs (c z).1 (c z).2).1,(graphs (c z).1 (c z).2).2.1⟩,?_⟩
  intro z zr zi
  let u:=(c z).1
  let v:=(c z).2
  have ur:u.val=z.re:=max_eq_right zr
  obtain ⟨_,_,fp,hp,low,first,last,upper⟩:=graphs u v
  have ray:orientationRay ((θ*v.val:ℝ):OrientationCircle)=Complex.exp (((k*v.val:ℝ):ℂ)*I):=by
    simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one]
    dsimp only [k]
    ring_nf
  have scale:(Real.exp u.val*R) • orientationRay ((θ*v.val:ℝ):OrientationCircle)=Complex.exp z*(R:ℂ):=by
    have ez:=congrArg Complex.exp (closedLogQuadrantCoordinates_linear kn zr zi)
    change Complex.exp ((u.val:ℂ)+((k*v.val:ℝ):ℂ)*I)=Complex.exp z at ez
    rw [←ez,Complex.exp_add,ray,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp]
    ring
  have turn:=closedLogQuadrantCoordinates_turn kn z zi
  change c (z+(k:ℂ)*I)=(u,⟨v.val+1,add_nonneg (show (0:ℝ)≤v.val from v.property) zero_le_one⟩) at turn
  change P (F (c z))=_ ∧ P (H (c z))=_ ∧ 0<h (F (c (z+(k:ℂ)*I))) ∧ h (F (c (z+(k:ℂ)*I)))<h (H (c z)) ∧ h (H (c z))<h (F (c z)) ∧ h (F (c z))<_
  rw [turn]
  exact ⟨fp.trans scale,hp.trans scale,low,first,last,ur ▸ upper⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_positive_primary_gap_leaf_contains_two_physical_logarithmic_quadrants_with_the_exact_exponential_projection_strict_consecutive_height_interleaving_and_square_root_growth
