import TwoAxisHelicoid.PaperOnEverySmallRegularPhysicalPlaqueOfAGlobalEmbeddedHarmonicDiskItsOneHeightConjugateOscillatesByAtMostAQuarterOfTheActualPositiveSeedHeight
import TwoAxisHelicoid.PaperEveryRegularlyChordBoundedHarmonicDiskAtPositiveExcessAboveAnArbitraryAffinePlaneHasAUniformTrueProjectedSection
import TwoAxisHelicoid.PaperRawEndLimit
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
import TwoAxisHelicoid.PaperEachLowExteriorPointOfAnyPositiveFirstMergerLeafEvenWithUnboundedHeightStartsAProportionalProjectionSectionWhoseHeightIsControlledByTheSeedAlone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped RealInnerProductSpace Topology ContDiff
/-- One physical conjugate is propagated across every uniform local horizontal section with error bounded by a quarter of its original center height. The graph lies in the seed's own genuine leaf. All sufficiently low positive sheets near a regular face point share the same fixed horizontal radius. -/
theorem RawEndLimit.low_seeds_of_an_actual_leaf_at_any_regular_point_of_an_affine_flat_face_have_uniform_exact_projection_charts_preserving_the_physical_conjugate_up_to_a_quarter_of_their_height_excess
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}{c:ℝ}(flat:IsFlatBlowdownPlane D.atlas n c){w x:E3}(regular:w∉D.P)(xr:x∈D.L\D.P)
    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(emb:Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)))
    (ran:range (fun v:complexUnitDisk=>Z (v:ℂ))=D.atlas.leaf x)
    (geo:∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(rep:∀v∈complexUnitDisk,(F v).re=inner ℝ n (Z v)-c ∧ (F v).im=φ (Z v)):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-c
    ∃η ρ δ:ℝ,0<η ∧ 0<ρ ∧ 0<δ ∧ ∀y∈D.atlas.leaf x,dist y w<η→0<H y→H y<δ→
      ∃G:C(ball (P y) ρ,E3),(∀z,P y=z.val→G z=y) ∧
        ∀z,G z∈D.atlas.leaf x ∧ P (G z)=z.val ∧ H y/2≤H (G z) ∧ H (G z)≤2*H y ∧ |φ (G z)-φ y|≤H y/4:=by
  intro P H
  obtain ⟨η,R,m,B,ep,rp,rsmall,mp,_,charts⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks D.finer D.atlas regular (D.regular w regular) D.hits D.outside
  let ρ:=m*(R/256)/2
  let δ:=m*R/128
  have posρ:0<ρ:=by dsimp [ρ];positivity
  have posδ:0<δ:=by dsimp [δ];positivity
  refine ⟨η,ρ,δ,ep,posρ,posδ,?_⟩
  intro y yl near hp low
  have yr:=D.atlas.leaf_subset_regular xr yl
  have own:D.atlas.leaf y=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint y x).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) yl)
  obtain ⟨Q,_,leaf,chords,_⟩:=charts y yr.1 near
  let X:=fun u:ℂ=>coordinateToEuclidean (Q.position u)
  have x0:X 0=y:=Q.center
  have positive:∀v∈D.atlas.leaf y,0<H v:=by
    have yp:c < inner ℝ y n:=by
      change 0 < inner ℝ n y-c at hp
      rw [real_inner_comm]
      linarith only [hp]
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yp.ne').resolve_right (fun bad=>yp.asymm (bad y (D.atlas.mem_leaf_self _)))
    intro v hv
    change 0 < inner ℝ n v-c
    rw [real_inner_comm]
    exact sub_pos.mpr (all _ hv)
  have dom:closedBall (0:ℂ) R⊆ball 0 (1/4096):=closedBall_subset_ball rsmall
  have ct:ContinuousOn X (closedBall 0 R):=(coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn).mono dom
  have harmonic:HarmonicOnNhd (fun u=>H (X u)) (ball 0 R):=fun z hz=>((Q.harmonic z (dom (ball_subset_closedBall hz))).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)).sub (harmonicAt_const c)
  have small:64*H (X 0)/R≤ m/2:=by
    rw [x0]
    apply (div_le_iff₀ rp).mpr
    change H y< m*R/128 at low
    linarith only [low]
  obtain ⟨T,t0,properties⟩:=a_uniformly_chord_bounded_minimal_disk_admits_an_exact_projected_section_with_two_sided_excess_control_above_any_affine_face X c flat.1 rp mp ct (fun u hu v hv=>(chords u hu v hv).1) harmonic (fun u hu=>positive _ (leaf u (ball_subset_closedBall hu))) small
  have patch(z:ℂ)(hz:z∈ball (0:ℂ) R):ContDiffAt ℝ ∞ X z ∧ (inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) ∧ Injective (fderiv ℝ X z):=by
    have within:=dom (ball_subset_closedBall hz)
    have dd:=(Q.analytic z within).differentiableAt
    have eq:fderiv ℝ X z=coordinateToEuclidean.comp (fderiv ℝ Q.position z):=(coordinateToEuclidean.hasFDerivAt.comp z dd.hasFDerivAt).fderiv
    have dots:=(conformalCoordinateDerivatives_iff_dot dd).mp (Q.conformal z within)
    refine ⟨(coordinateToEuclidean.analyticAt _ |>.comp (Q.analytic z within)).contDiffAt,?_,?_⟩
    · rw [eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
      refine ⟨(coordinate_euclidean_inner _ _).trans dots.2,?_⟩
      have lengths:=dots.1
      rw [←coordinate_euclidean_inner,←coordinate_euclidean_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at lengths
      nlinarith only [lengths,norm_nonneg (coordinateToEuclidean (fderiv ℝ Q.position z 1)),norm_nonneg (coordinateToEuclidean (fderiv ℝ Q.position z I))]
    · rw [eq]
      exact surfaceCartesianEquiv.symm.injective.comp (Q.regular z within)
  have osc:=the_oscillation_of_one_physical_conjugate_on_a_small_conformal_plaque_of_a_genuine_positive_leaf_is_controlled_by_its_actual_central_height Z F H φ emb geo an rep X rp
    (fun z hz=>ran ▸ own ▸ leaf z (ball_subset_closedBall hz)) patch harmonic (fun z hz=>positive _ (leaf z (ball_subset_closedBall hz)))
  let V:=ball (P y) ρ
  let k(z:V):ball (P (X 0)) ρ:=⟨z.val,by rw [x0];exact z.property⟩
  have kc:Continuous k:=Continuous.subtype_mk continuous_subtype_val _
  have sub:closedBall (0:ℂ) (R/256)⊆closedBall 0 R:=closedBall_subset_closedBall (by linarith)
  let G:C(V,E3):=⟨fun z=>X (T (k z)),ct.comp_continuous (T.continuous.comp kc) (fun z=>sub (properties (k z)).1)⟩
  refine ⟨G,?_,?_⟩
  · intro z eq
    have ke:k z=⟨P (X 0),mem_ball_self posρ⟩:=Subtype.ext (eq.symm.trans (congrArg P x0.symm))
    change X (T (k z))=y
    rw [ke,t0,x0]
  · intro z
    obtain ⟨inDisk,inj,lo,hi⟩:=properties (k z)
    exact ⟨own ▸ leaf _ (sub inDisk),inj,(congrArg (fun v=>H v/2) x0.symm).le.trans lo,hi.trans_eq (congrArg (fun v=>2*H v) x0),by change |φ (X (T (k z)))-φ y|≤H y/4; rw [←x0]; exact osc _ inDisk⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.low_seeds_of_an_actual_leaf_at_any_regular_point_of_an_affine_flat_face_have_uniform_exact_projection_charts_preserving_the_physical_conjugate_up_to_a_quarter_of_their_height_excess

