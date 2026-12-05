import TwoAxisHelicoid.PaperAsLongAsOneFixedFrameRemainsCloseToTheOriginalMovingCentralPlanesEveryOriginalEquatorialSeedHasAFixedFrameMaterialDiskOfUniformRelativeSizeWithControlledHeightSlope

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

private theorem across_two_unoriented_steps {x n m:E3}{t:ℝ}
    (one:‖x-n‖≤t ∨ ‖x+n‖≤t)(two:‖n-m‖≤t ∨ ‖n+m‖≤t):
    ‖x-m‖≤2*t ∨ ‖x+m‖≤2*t:=by
  rcases one with h|h <;> rcases two with w|w
  · left;calc
      ‖x-m‖=‖(x-n)+(n-m)‖:=by congr 1;abel
      _≤_ :=(norm_add_le _ _).trans (by linarith)
  · right;calc
      ‖x+m‖=‖(x-n)+(n+m)‖:=by congr 1;abel
      _≤_ :=(norm_add_le _ _).trans (by linarith)
  · right;calc
      ‖x+m‖=‖(x+n)-(n-m)‖:=by congr 1;abel
      _≤_ :=(norm_sub_le _ _).trans (by linarith)
  · left;calc
      ‖x-m‖=‖(x+n)-(n+m)‖:=by congr 1;abel
      _≤_ :=(norm_sub_le _ _).trans (by linarith)

private theorem abs_height_of_unoriented_tilt (x:E3){n m:E3}{t:ℝ}(two:‖n-m‖≤t ∨ ‖n+m‖≤t):
    |inner ℝ x n|≤|inner ℝ x m|+‖x‖*t:=by
  rcases two with w|w
  · have cs:=abs_real_inner_le_norm x (n-m)
    have tri:=abs_add_le (inner ℝ x n-inner ℝ x m) (inner ℝ x m)
    rw [inner_sub_right] at cs
    rw [sub_add_cancel] at tri
    linarith only [cs,tri,mul_le_mul_of_nonneg_left w (norm_nonneg x)]
  · have cs:=abs_real_inner_le_norm x (n+m)
    have tri:=abs_add_le (inner ℝ x n+inner ℝ x m) (-inner ℝ x m)
    rw [inner_add_right] at cs
    rw [←sub_eq_add_neg,add_sub_cancel_right,abs_neg] at tri
    linarith only [cs,tri,mul_le_mul_of_nonneg_left w (norm_nonneg x)]

/-- At a point whose actual projected radius is r, use the independently
sampled plane at scale a/r. Curvature is bounded by εa/r and the unoriented
material Gauss tilt from the fixed frame by 2ε, simultaneously at all radii
and for every sheet visiting this region. -/
theorem every_material_point_in_a_finite_fixed_frame_tracking_annulus_with_normalized_height_at_most_eight_times_the_tracking_tolerance_has_small_true_gauss_tilt_and_inverse_radial_curvature
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    let X:=coordinateToEuclidean ∘ s.position
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀r≥1,∀m:E3,∀mu:‖m‖=1,
      (‖u (a/r)-m‖≤ε ∨ ‖u (a/r)+m‖≤ε) → ∀p:s.carrier,
      ‖concentrationPlaneProjection mu (a • X p)‖=r →
      |inner ℝ (a • X p) m|≤8*ε*r →
      surfaceCurvatureScale s.position p<ε*(a/r) ∧ (‖N (X p)-m‖≤2*ε ∨ ‖N (X p)+m‖≤2*ε) := by
  intro X
  obtain ⟨θ,tp,flat⟩:=every_unmarked_original_surface_has_one_fixed_positive_spatial_equatorial_aperture_independent_of_accuracy_on_which_all_material_curvatures_and_gauss_line_tilts_flatten_at_all_far_scales s normal choice
  let η:=min (θ/16) (1/16:ℝ)
  have hp:0<η:=lt_min (by positivity) (by norm_num)
  have ht:η≤θ/16:=min_le_left _ _
  have hs:η≤1/16:=min_le_right _ _
  refine ⟨η,hp,?_⟩
  intro ε eb
  obtain ⟨δ,δp,control⟩:=flat 1 zero_lt_one 2 ε eb.1
  refine ⟨δ,δp,?_⟩
  intro a ab r r1 m mu near p projected high
  let b:=a/r
  have rp:0<r:=zero_lt_one.trans_le r1
  have bb:b∈Ioo (0:ℝ) δ:=⟨div_pos ab.1 rp,(div_le_self ab.1.le r1).trans_lt ab.2⟩
  let y:=b • X p
  let P:=concentrationPlaneProjection mu
  have link:a • X p=r • y:=by change a • X p=r • ((a/r) • X p);rw [smul_smul,mul_div_cancel₀ _ rp.ne']
  have size:‖P y‖=1:=by
    change ‖P (a • X p)‖=r at projected
    rw [link,map_smul,norm_smul,Real.norm_of_nonneg rp.le] at projected
    exact (mul_left_cancel₀ rp.ne') (projected.trans (mul_one r).symm)
  have low:|inner ℝ y m|≤8*ε:=by
    rw [link,real_inner_smul_left,abs_mul,abs_of_pos rp] at high
    exact le_of_mul_le_mul_left (high.trans_eq (mul_comm _ r)) rp
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1
  have lo:1≤‖y‖:=size ▸ (concentrationPlaneProjection_properties mu).2.2.1 y
  have hi:‖y‖≤2:=by
    have split:‖y‖≤1+|inner ℝ y m|:=by calc
      ‖y‖=‖concentrationPlaneInclusion mu (P y)+inner ℝ y m • m‖:=congrArg norm (dec y).symm
      _≤_ :=(norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties mu).2.2.2,size,norm_smul,Real.norm_eq_abs,mu,mul_one])
    linarith only [split,low,eb.2,hs]
  have moving:|inner ℝ y (u b)|≤θ*‖y‖:=by
    have angle:=abs_height_of_unoriented_tilt y near
    have bound:=mul_le_mul_of_nonneg_right hi eb.1.le
    have large:=mul_le_mul_of_nonneg_left lo tp.le
    change |inner ℝ y (u b)|≤|inner ℝ y m|+‖y‖*ε at angle
    linarith only [angle,bound,large,low,eb.2,ht,eb.1]
  obtain ⟨curv,normalTilt⟩:=control b bb p ⟨lo,hi⟩ moving
  exact ⟨curv,across_two_unoriented_steps (normalTilt.imp le_of_lt le_of_lt) near⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_material_point_in_a_finite_fixed_frame_tracking_annulus_with_normalized_height_at_most_eight_times_the_tracking_tolerance_has_small_true_gauss_tilt_and_inverse_radial_curvature
