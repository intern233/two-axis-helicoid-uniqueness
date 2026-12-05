import TwoAxisHelicoid.PaperEverySufficientlyFarOriginalMaterialPointInOneFixedPositiveEquatorialConeLiesAtAnyChosenRadialDepthAndPhaseInTheTrueInfiniteOrderedSpiral
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem every_unmarked_original_surface_has_uniformly_small_actual_gauss_line_tilt_in_a_positive_equatorial_cone_about_its_fixed_spiral_plane
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (ε:ℝ)(ep:0<ε):
    ∃δ>0,∃R>0,∀p:M,R≤‖(p:E3)‖ → |inner ℝ (‖(p:E3)‖⁻¹ • (p:E3)) m|<δ →
      ‖N p-m‖≤ε ∨ ‖N p+m‖≤ε:=by
  let X:=coordinateToEuclidean ∘ s.position
  let P:=concentrationPlaneProjection mu
  obtain ⟨η,ηp,go⟩:=every_distant_original_point_in_one_fixed_positive_equatorial_cone_can_be_placed_at_a_prescribed_radial_depth_and_inside_any_desired_full_phase_interval_of_an_actual_entire_ordered_spiral s (hs ▸ normal) mu fixed 1 le_rfl
  let d:=min η ε
  obtain ⟨σ,sp,K,kp,window⟩:=go d ⟨lt_min ηp ep,min_le_left ..⟩ 1 one_pos 1 le_rfl 1 le_rfl le_rfl 0 (by simp)
  let δ:=min (σ/2) (1/2)
  refine ⟨δ,lt_min (by positivity) (by norm_num),2*(K+1),by positivity,?_⟩
  intro p pr eq
  let v:E3:=p
  let h:=inner ℝ v m
  have vp:0<‖v‖:=(by positivity : 0<2*(K+1)).trans_le pr
  change |inner ℝ (‖v‖⁻¹ • v) m|<δ at eq
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr vp),←div_eq_inv_mul] at eq
  have low:|h|<δ*‖v‖:=(div_lt_iff₀ vp).mp eq
  have split:concentrationPlaneInclusion mu (P v)+inner ℝ v m • m=v:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 v
  have norm:‖v‖≤‖P v‖+|h|:=by
    have e:=norm_add_le (concentrationPlaneInclusion mu (P v)) (h • m)
    simpa only [show concentrationPlaneInclusion mu (P v)+h • m=v from split,(concentrationPlaneProjection_properties mu).2.2.2,norm_smul,Real.norm_eq_abs,mu,mul_one] using e
  have half:‖v‖/2≤‖P v‖:=by linarith only [norm,low,mul_le_mul_of_nonneg_right (min_le_right (σ/2) (1/2:ℝ)) vp.le]
  have slab:|h|≤σ*‖P v‖:=by nlinarith only [low,mul_le_mul_of_nonneg_right (min_le_left (σ/2) (1/2:ℝ)) vp.le,mul_le_mul_of_nonneg_left half sp.le]
  have far:K<‖P v‖:=by linarith only [pr,half,show ‖(p:E3)‖=‖v‖ from rfl]
  let q:=j.symm p
  have exactX:X q=v:=(jp _).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
  obtain ⟨_,t,_,F,base,_,_,geo,_⟩:=window q (by change |inner ℝ (X q) m|≤σ*‖P (X q)‖;rwa [exactX]) (by change K<‖P (X q)‖;rwa [exactX])
  have take:= (geo ⟨1,show (1:ℝ)≤1 from le_rfl⟩ t).2.2.2.2.2
  change ‖N (X (F (⟨1,show (1:ℝ)≤1 from le_rfl⟩,t)))-m‖<d ∨ ‖N (X (F (⟨1,show (1:ℝ)≤1 from le_rfl⟩,t)))+m‖<d at take
  rw [base,exactX] at take
  exact take.imp (fun h=>h.le.trans (min_le_right ..)) (fun h=>h.le.trans (min_le_right ..))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_surface_has_uniformly_small_actual_gauss_line_tilt_in_a_positive_equatorial_cone_about_its_fixed_spiral_plane
