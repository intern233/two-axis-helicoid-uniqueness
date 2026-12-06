import TwoAxisHelicoid.PaperEveryOriginalUnmarkedSurfaceHasUniformlySmallGaussTiltInAPositivePhysicalEquatorialConeAboutItsFixedSpiralPlaneWithNoAxialOrSymmetryHypotheses
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- For every closed band disjoint from both polar directions, height
is a proper function on the entire original material in that band. The
radial estimate holds at actual points, independently of conformal filling. -/
theorem on_each_unmarked_original_surface_the_fixed_physical_height_is_proper_on_every_closed_band_away_from_both_polar_gauss_directions_and_grows_at_least_linearly_in_the_physical_radius_there
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (k:ℝ)(kk:k<1):
    let L:={p:M | |inner ℝ m (N (p:E3))|≤k}
    let h:=fun p:M=>inner ℝ (p:E3) m
    (∃δ>0,∃R>0,∀p∈L,R≤‖(p:E3)‖ → δ*‖(p:E3)‖≤|h p|) ∧ IsProperMap (fun p:L=>h p.val):=by
  intro L h
  let ε:=(1-k)/2
  have ep:0<ε:=by dsimp [ε];linarith
  obtain ⟨δ,dp,R,rp,near⟩:=every_unmarked_original_surface_has_uniformly_small_actual_gauss_line_tilt_in_a_positive_equatorial_cone_about_its_fixed_spiral_plane s hs j jp normal mu fixed ε ep
  have self:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,mu];norm_num
  have g(p:M)(pin:p∈L)(far:R≤‖(p:E3)‖):δ*‖(p:E3)‖≤|h p|:=by
    have pp:0<‖(p:E3)‖:=rp.trans_le far
    by_contra! low
    have eq:|inner ℝ (‖(p:E3)‖⁻¹ • (p:E3)) m|<δ:=by
      rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr pp),←div_eq_inv_mul]
      exact (div_lt_iff₀ pp).mpr low
    have band:=abs_le.mp (show |inner ℝ m (N (p:E3))|≤k from pin)
    rcases near p far eq with pos|neg
    · have osc:=abs_real_inner_le_norm m (N (p:E3)-m)
      rw [inner_sub_right,self,mu,one_mul] at osc
      dsimp only [ε] at pos
      linarith only [(abs_le.mp (osc.trans pos)).1,band.2,kk]
    · have osc:=abs_real_inner_le_norm m (N (p:E3)+m)
      rw [inner_add_right,self,mu,one_mul] at osc
      dsimp only [ε] at neg
      linarith only [(abs_le.mp (osc.trans neg)).2,band.1,kk]
  refine ⟨⟨δ,dp,R,rp,g⟩,?_⟩
  have cn:Continuous (fun p:M=>N (p:E3)):=normal.continuous.comp_continuous continuous_subtype_val (fun x=>x.property)
  have lc:IsClosed L:=isClosed_le (continuous_const.inner cn).abs continuous_const
  have mc:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  let X:=fun p:L=>(p.val:E3)
  have proper:IsProperMap X:=mc.isClosedEmbedding_subtypeVal.isProperMap.comp lc.isClosedEmbedding_subtypeVal.isProperMap
  have ct:Continuous (fun p:L=>h p.val):=(continuous_subtype_val.comp continuous_subtype_val).inner continuous_const
  refine isProperMap_iff_isCompact_preimage.mpr ⟨ct,?_⟩
  intro K ck
  obtain ⟨B,bd⟩:=ck.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  apply (proper.isCompact_preimage (isCompact_closedBall (0:E3) (max R (B/δ)))).of_isClosed_subset (ck.isClosed.preimage ct)
  intro p hp
  change ‖X p-0‖ ≤ max R (B/δ)
  rw [sub_zero]
  by_cases thin:‖X p‖<R
  · exact thin.le.trans (le_max_left ..)
  · have gb:=g p.val p.property (not_lt.mp thin)
    have ee:=bd (h p.val) hp
    change |h p.val|≤B at ee
    exact ((le_div_iff₀ dp).mpr (by rw [mul_comm];exact gb.trans ee)).trans (le_max_right ..)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_each_unmarked_original_surface_the_fixed_physical_height_is_proper_on_every_closed_band_away_from_both_polar_gauss_directions_and_grows_at_least_linearly_in_the_physical_radius_there
