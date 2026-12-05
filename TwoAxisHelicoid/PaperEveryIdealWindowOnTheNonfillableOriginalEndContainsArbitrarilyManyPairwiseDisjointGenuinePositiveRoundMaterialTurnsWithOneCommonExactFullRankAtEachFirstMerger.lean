import TwoAxisHelicoid.PaperSmallExactRoundCylindersAboutAnActualCentralBlowdownSingularityHaveOneCompactRegularPhysicalBandContainingTheirEntireSurfaceIndependentThinPart
import TwoAxisHelicoid.PaperEveryOpenIdealAngleWindowOfAnOriginalFiniteModulusCollarHasArbitrarilyManyUniformlySeparatedActualIdealMarks
import TwoAxisHelicoid.PaperTheSameMovingExactNormalFiberOverEveryCompactRegularCentralPlaneRegionHasUnboundedMarkedMultiplicityUniformlyOverTheEntireIdealCircle
import TwoAxisHelicoid.PaperEveryActualLowMaterialSeedOnAnyPrescribedRayOfEverySmallCircleAboutASpecifiedNonzeroSingularityHasTheSamePositiveOneTurnRankAndALengthControlledReturnInAnyPrescribedThinSlab
import TwoAxisHelicoid.PaperOriginalBoundedLengthPathsRetainIdealAngle
import TwoAxisHelicoid.PaperRawCompactSpatialHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal NNReal unitInterval
/-- Every open window of ideal angles contains arbitrarily many pairwise
disjoint entire material turns over the same true circle. All turns have
the same positive direction and the same complete open fiber rank at a
prescribed ray; the two constants are independent of the ideal window. -/
theorem FirstMergerRawBlowdown.every_ideal_window_has_arbitrarily_many_disjoint_actual_positive_round_material_turns_of_the_same_full_rank_at_any_fixed_ray
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)(rR:r₀<R₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r₀,∀z:ℂ,r₀<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w m=0):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun i (p q:s.carrier)=>{h:ℝ|h∈Ioo (inner ℝ (X i p) m) (inner ℝ (X i q) m) ∧ π (X i p)+h • m∈range (X i)}
    ∃R M:ℝ,0<R ∧ 0<M ∧ ∀r∈Ioc (0:ℝ) R,∃(e:ℝ)(k:ℕ),(e=1 ∨ e= -1) ∧ (k:ℝ)≤M ∧
      ∀β:ℝ,∀ε>0,∀v:RoundEndIdealCircle r₀,∀V∈𝓝 (v:ℂ),∀n:ℕ,∀ᶠ i in (D.l:Filter ℕ),
        ∃b:Fin n→C(unitInterval,s.carrier),Pairwise (fun g h=>Disjoint (range (b g)) (range (b h))) ∧
        ∀g,(∀t:unitInterval,j (b g t)∈d.source ∧ d (j (b g t))∈V ∧
          P (X i (b g t))=P w+r • orientationRay ((β+e*t.val:ℝ):OrientationCircle) ∧
          |inner ℝ (X i (b g t)) m|<ε) ∧
          inner ℝ (X i (b g 0)) m < inner ℝ (X i (b g 1)) m ∧
          (E i (b g 0) (b g 1)).Finite ∧ Nat.card (E i (b g 0) (b g 1))=k ∧
          eVariationOn (X i ∘ b g) univ≤ENNReal.ofReal (8*Real.pi*r):=by
  classical
  intro X P π E
  obtain ⟨R,M,pos,mp,turns⟩:=all_actual_low_physical_seeds_at_any_prescribed_ray_of_every_sufficiently_small_round_circle_about_a_nonzero_singularity_return_in_an_arbitrarily_thin_slab_with_identical_positive_bounded_rank_and_length_at_most_eight_pi_r s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nz ws level flat
  have wn:=norm_pos_iff.mpr nz
  refine ⟨min R (‖w‖/2),M,lt_min pos (half_pos wn),mp,?_⟩
  intro r rr
  have rp:=rr.1
  obtain ⟨e,k,sign,bnd,all⟩:=turns r ⟨rp,rr.2.trans (min_le_left _ _)⟩
  refine ⟨e,k,sign,bnd,?_⟩
  intro β ε ep v V near n
  obtain ⟨C,ξ,xp,cc,reg,base,band⟩:=D.each_smaller_central_circle_around_its_genuine_unit_contact_has_a_fixed_compact_regular_physical_band flat ws level rp ((rr.2.trans (min_le_right _ _)).trans_lt (half_lt_self wn))
  let J:=concentrationPlaneInclusion flat.1
  let z:=w+J (r • orientationRay (β:OrientationCircle))
  have rad(t:OrientationCircle):‖r • orientationRay t‖=r:=by rw [norm_smul,Real.norm_of_nonneg rp.le,orientationRay_norm,mul_one]
  have safe:=base _ (rad (β:OrientationCircle))
  obtain ⟨η,hp,inV⟩:=Metric.mem_nhds_iff.mp near
  obtain ⟨u,δ,dp,marks,apart⟩:=every_positive_round_end_ideal_window_contains_arbitrarily_large_finite_strictly_separated_families rpos v (show 0<η/2 by positivity) n
  let τ:=min δ (η/4)
  have tp:0<τ:=lt_min dp (by positivity)
  obtain ⟨h,hp',make⟩:=all β (min ε ξ) (lt_min ep xp)
  obtain ⟨O,_,inside,counts⟩:=all_moving_ideal_angles_have_unbounded_multiplicity_on_all_moving_original_normal_fibers_near_a_regular_compact_central_plane_piece s rfl normal hS j jp d rpos rR ad target cofinal core lim D.finer D.marks.shrinks D.atlas D.origin D.singular D.regular D.hits D.outside flat {z} isCompact_singleton (by rintro _ rfl;exact safe) hp' tp
  let B:ℝ≥0:=⟨8*Real.pi*r,by positivity⟩
  have shr:=D.marks.shrinks.mono_left D.finer
  have control:=original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle s rfl j jp normal hS d ad core rpos target lim D.marks.positive shr cc (fun x hx eq=>reg x hx (eq ▸ D.origin)) (by
    intro x hx
    obtain ⟨U,nearU,Bd,uc⟩:=D.regular x (reg x hx)
    exact ⟨U,nearU,Bd,D.finer uc⟩) B tp
  have clear:=raw_compact_region_away_origin_avoids_original_core (s:=s) shr cc (fun zero=>reg _ zero D.origin) (j.isCompact_preimage.mpr core)
  filter_upwards [make,counts 1,control,clear] with i lifts mult osc source
  have seed(g:Fin n):∃(p:s.carrier)(b:ℝ),|b|<h ∧ X i p=z+b • m ∧ dist (d (j p)) (u g:ℂ)<τ:=by
    obtain ⟨F,fc,hit⟩:=mult z (inside (mem_singleton z)) (u g)
    obtain ⟨b,bm⟩:=Finset.card_pos.mp (show 0<F.card by omega)
    obtain ⟨sz,p,eq,_,label⟩:=hit b bm
    exact ⟨p,b,sz,eq,label⟩
  choose p b sz eq label using seed
  choose γ start body up fi rank speed len using fun g=>lifts (p g) (b g) (sz g) (eq g)
  have fits(g:Fin n)(t:unitInterval):X i (γ g t)∈C:=by
    apply band
    · change ‖P (X i (γ g t))-P w‖=r
      rw [show P (X i (γ g t))=_ from (body g t).1,add_sub_cancel_left,rad]
    · exact (show |inner ℝ (X i (γ g t)) m| < min ε ξ by simpa only [sub_zero] using (body g t).2.1).trans_le (min_le_right _ _)
  have nearMark(g:Fin n)(t:unitInterval):dist (d (j (γ g t))) (u g:ℂ)<2*τ:=by
    have leB:eVariationOn (X i ∘ γ g) univ≤(B:ℝ≥0∞):=by
      rw [←ENNReal.ofReal_coe_nnreal]
      exact len g
    have same:=osc (γ g) leB (fits g) t 0
    rw [start g] at same
    linarith only [same,label g,dist_triangle (d (j (γ g t))) (d (j (p g))) (u g:ℂ)]
  refine ⟨γ,?_,?_⟩
  · intro g h ne
    rw [Set.disjoint_left]
    rintro x ⟨t,rfl⟩ ⟨t',eq'⟩
    have a₁:=nearMark g t
    have a₂:=nearMark h t'
    rw [eq'] at a₂
    linarith only [apart g h ne,a₁,a₂,min_le_left δ (η/4),dist_triangle_left (u g:ℂ) (u h:ℂ) (d (j (γ g t)))]
  · intro g
    refine ⟨?_,by simpa only [start g] using up g,by simpa only [start g] using fi g,by simpa only [start g] using rank g,len g⟩
    intro t
    have sc:j (γ g t)∈d.source:=by simpa only [mem_preimage,mem_compl_iff,not_not] using source (γ g t) (fits g t)
    have close:dist (d (j (γ g t))) (v:ℂ)<η:=by
      linarith only [nearMark g t,marks g,min_le_right δ (η/4),dist_triangle (d (j (γ g t))) (u g:ℂ) (v:ℂ)]
    refine ⟨sc,inV (mem_ball.mpr close),(body g t).1,?_⟩
    exact (show |inner ℝ (X i (γ g t)) m| < min ε ξ by simpa only [sub_zero] using (body g t).2.1).trans_le (min_le_left _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_ideal_window_has_arbitrarily_many_disjoint_actual_positive_round_material_turns_of_the_same_full_rank_at_any_fixed_ray
