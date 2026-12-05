import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalEndEveryActualMaterialSequenceTendingToARegularPointOfAnyGenuineBlowdownFlattensInRescaledCurvatureAndGaussLineInItsTrueMovingPhysicalFrame
import TwoAxisHelicoid.PaperOneFixedDoubleConeBoundOfEachUnmarkedOriginalSurfaceControlsAllSecantsOfItsActualCurvatureColumnsAtEveryScaleAndForEveryTruePlaneNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A single positive angular aperture works for every requested curvature
and Gauss-line accuracy in every compact rescaled annulus. In particular,
the aperture does not shrink as the accuracy tends to zero. -/
theorem every_unmarked_original_surface_has_one_fixed_positive_spatial_equatorial_aperture_independent_of_accuracy_on_which_all_material_curvatures_and_gauss_line_tilts_flatten_at_all_far_scales
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    let X:=coordinateToEuclidean ∘ s.position
    ∃θ>0,∀r>0,∀R:ℝ,∀ε>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p:s.carrier,
      ‖a • X p‖∈Icc r R → |inner ℝ (a • X p) (u a)| ≤ θ*‖a • X p‖ →
      surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε) := by
  intro X
  obtain ⟨C,c1,cone⟩:=the_entire_genuine_curvature_columns_of_all_raw_blowdowns_of_one_unmarked_original_surface_obey_one_uniform_two_point_spatial_cone_bound s
  have cp:0<C:=by linarith
  let θ:ℝ:=(2*C)⁻¹
  have tp:0<θ:=inv_pos.mpr (by positivity)
  refine ⟨θ,tp,?_⟩
  intro r rp R ε ep
  let good:=fun a (p:s.carrier)=>surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε)
  change ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p:s.carrier,‖a • X p‖∈Icc r R → |inner ℝ (a • X p) (u a)| ≤ θ*‖a • X p‖ → good a p
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i := by dsimp [e];positivity
  choose a ab p ann thin fail using fun i:ℕ=>bad (e i) (ep' i)
  have ap(i:ℕ):0<a i := (ab i).1
  have ez:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).2.le) ez
  obtain ⟨f,_,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a ap sh
  let v:=fun i=>u (a (f i))
  let Y:=fun i=>a (f i) • X (p (f i))
  have cv : ∀ᶠ i in (D.l:Filter ℕ),v i∈sphere (0:E3) 1 := .of_forall (fun i=>by change dist (u (a (f i))) 0=1;rw [dist_zero_right,choice.1])
  have cy : ∀ᶠ i in (D.l:Filter ℕ),Y i∈closedBall (0:E3) R := .of_forall (fun i=>mem_closedBall_zero_iff.mpr (ann (f i)).2)
  obtain ⟨m,_,mlim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map v) cv
  obtain ⟨x,_,xlim⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (D.l.map Y) cy
  have mc:Tendsto v (D.l:Filter ℕ) (𝓝 m) := mlim
  have xc:Tendsto Y (D.l:Filter ℕ) (𝓝 x) := xlim
  have xn:x≠0:=norm_pos_iff.mp (rp.trans_le (ge_of_tendsto xc.norm (.of_forall (fun i=>(ann (f i)).1))))

  have waist:|inner ℝ x m|≤θ*‖x‖ := le_of_tendsto_of_tendsto' (xc.inner (𝕜:=ℝ) mc).abs (tendsto_const_nhds.mul xc.norm) (fun i=>thin (f i))
  have central:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice mc
  have regular:x∉D.P := by
    intro xs
    have bound:=(cone D central x xs 0 D.origin).2
    rw [sub_zero,dist_zero_right] at bound
    have small:=mul_le_mul_of_nonneg_left waist cp.le
    have id:C*θ=1/2:=by dsimp [θ];field_simp
    rw [←mul_assoc,id] at small
    linarith only [bound,small,norm_pos_iff.mpr xn]
  have works:=D.every_original_material_sequence_with_a_curvature_regular_spatial_limit_flattens_in_curvature_and_gauss_line_for_any_accurately_sampled_moving_plane normal choice mc (p ∘ f) xc regular ep
  obtain ⟨i,done⟩:=works.exists
  exact fail (f i) done

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_surface_has_one_fixed_positive_spatial_equatorial_aperture_independent_of_accuracy_on_which_all_material_curvatures_and_gauss_line_tilts_flatten_at_all_far_scales
