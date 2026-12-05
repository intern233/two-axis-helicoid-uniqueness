import TwoAxisHelicoid.PaperAtEveryNonzeroSpatialEquatorialClusterOfEveryUnmarkedOriginalEndLimitAllActualRescaledMaterialCurvaturesVanishAndEveryPhysicalNormalLineTendsToTheMovingTrueEquatorialNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- On any fixed compact annulus of the rescaled physical space, one uniform
equatorial band gives any prescribed small curvature and tilt on all original
sheets at all sufficiently far scales. Both the samples and the original
normal are measured on the actual immersion. -/
theorem all_original_material_in_a_thin_equatorial_band_of_every_bounded_rescaled_annulus_is_uniformly_arbitrarily_flat_and_nearly_parallel_to_the_moving_sampled_central_plane
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {r R ε:ℝ} (rp:0<r) (ep:0<ε) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p:s.carrier,‖a • X p‖∈Icc r R →
      |inner ℝ (a • X p) (u a)| < δ →
      surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε) := by
  intro X
  let good:=fun a (p:s.carrier)=>surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε)
  change ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p:s.carrier,‖a • X p‖∈Icc r R → |inner ℝ (a • X p) (u a)| < δ → good a p
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i := by dsimp [e];positivity
  choose a ab p ann thin fail using fun i:ℕ=>bad (e i) (ep' i)
  have ap(i:ℕ):0<a i := (ab i).1
  have ez:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).2.le) ez
  obtain ⟨f,inc,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a ap sh
  let v:=fun i=>u (a (f i))
  let Y:=fun i=>a (f i) • X (p (f i))
  have cv : ∀ᶠ i in (D.l:Filter ℕ),v i∈sphere (0:E3) 1 := .of_forall (fun i=>by change dist (u (a (f i))) 0=1;rw [dist_zero_right,choice.1])
  have cy : ∀ᶠ i in (D.l:Filter ℕ),Y i∈closedBall (0:E3) R := .of_forall (fun i=>mem_closedBall_zero_iff.mpr (ann (f i)).2)
  obtain ⟨m,_,mlim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map v) cv
  obtain ⟨x,_,xlim⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (D.l.map Y) cy
  have mc:Tendsto v (D.l:Filter ℕ) (𝓝 m) := mlim
  have xc:Tendsto Y (D.l:Filter ℕ) (𝓝 x) := xlim
  have xn:x≠0:=norm_pos_iff.mp (rp.trans_le (ge_of_tendsto xc.norm (.of_forall (fun i=>(ann (f i)).1))))
  have eb:Tendsto (fun i=>e (f i)) (D.l:Filter ℕ) (𝓝 0) := (ez.comp inc.tendsto_atTop).mono_left D.finer
  have limit : Tendsto (fun i=>|inner ℝ (Y i) (v i)|) (D.l:Filter ℕ) (𝓝 0) :=
    squeeze_zero' (.of_forall (fun _=>abs_nonneg _)) (.of_forall (fun i=>(thin (f i)).le)) eb
  have zero:inner ℝ x m=0 := abs_eq_zero.mp (tendsto_nhds_unique (xc.inner (𝕜:=ℝ) mc).abs limit)
  have works := D.all_material_with_a_nonzero_equatorial_spatial_limit_has_vanishing_rescaled_curvature_and_its_gauss_lines_follow_the_moving_sampled_central_normal normal choice mc (p ∘ f) xc xn zero ep
  obtain ⟨i,done⟩:=works.exists
  exact fail (f i) done

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_in_a_thin_equatorial_band_of_every_bounded_rescaled_annulus_is_uniformly_arbitrarily_flat_and_nearly_parallel_to_the_moving_sampled_central_plane
