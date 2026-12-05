import TwoAxisHelicoid.PaperEveryWideGenuineCenteredLogarithmicSheetGivesDistantPhysicalDisksInTheTrueCollar
import TwoAxisHelicoid.PaperActualLogarithmicMaterialSheetsHaveConformalCollarCoordinatesOfUniformDistortion
import TwoAxisHelicoid.PaperUniformPhysicalCollarCollapseHoldsOnEveryFixedCentralLogarithmicDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- Deep physical log disks of any prescribed finite radius have uniformly
small image diameter in the original conformal collar, using the fact that
they extend as embedded physical log disks of an arbitrarily large fixed
radius. The bound is uniform in the initial physical radius. -/
theorem on_each_sufficiently_wide_original_log_sheet_fixed_disks_have_uniformly_small_collar_image
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){C:ℝ}(cp:0<C)(bounded:∀z∈d.target,‖z‖≤C)
    {m u:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀q:s.carrier,let y:=coordinateToEuclidean (s.position q)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε)
    {a ε:ℝ}(ap:0<a)(ep:0<ε):
    ∃A:ℝ,a<A ∧ ∀W:TrueCenteredAxialLogarithmicWindow s (N ∘ coordinateToEuclidean ∘ s.position) m u P A,
      ∃L:ℝ,∀x≥L,∀z w:ℂ,‖z‖≤a→‖w‖≤a→
        ∃(hz:W.threshold≤((x:ℂ)+z).re ∧ |((x:ℂ)+z).im|≤A)(hw:W.threshold≤((x:ℂ)+w).re ∧ |((x:ℂ)+w).im|≤A),
          dist (d (j (W.graph ⟨(x:ℂ)+z,hz⟩))) (d (j (W.graph ⟨(x:ℂ)+w,hw⟩)))<ε:=by
  obtain ⟨T,atT,small⟩:=bounded_distortion_disks_in_a_fixed_collar_collapse_every_fixed_central_disk ap cp (K:=4) (by norm_num) ep
  let A:=T+1
  have tA:T<A:=by dsimp [A];linarith
  refine ⟨A,atT.trans tA,?_⟩
  intro W
  obtain ⟨L,windows⟩:=any_wide_true_logarithmic_strip_has_uniformly_distant_centered_material_disks_inside_the_collar s j jp d core N mu P iso tilt
    (ap.trans (atT.trans tA)) (le_refl A) W
  refine ⟨L,?_⟩
  intro x hx z w zsmall wsmall
  obtain ⟨fit,f,fc,fi,inside,project,near,agree⟩:=windows x hx
  obtain ⟨e,src,fn,est⟩:=an_original_logarithmic_material_sheet_defines_a_bounded_distortion_chart_in_the_true_collar
    s hs j jp normal hS d atlas mu P iso isOpen_ball f fc fi inside (Complex.exp_ne_zero _) project near
  have within:closedBall (0:ℂ) T⊆ball (0:ℂ) A:=closedBall_subset_ball tA
  have eq(v:ℂ)(hv:v∈ball (0:ℂ) A):e v=d (j (W.graph ⟨(x:ℂ)+v,fit v hv⟩)):=by
    rw [fn];change d (f v)=_;rw [agree v hv (fit v hv)]
  have zdom:z∈ball (0:ℂ) A:=mem_ball_zero_iff.mpr (zsmall.trans_lt (atT.trans tA))
  have wdom:w∈ball (0:ℂ) A:=mem_ball_zero_iff.mpr (wsmall.trans_lt (atT.trans tA))
  have cap(v:ℂ)(hv:v∈ball (0:ℂ) T):‖e v‖≤C:=by
    rw [fn]
    exact bounded _ (d.map_source (inside (within (ball_subset_closedBall hv))))
  have result:=small e (src.symm ▸ within) cap
    (fun v _ hv=>(est v (within (mem_closedBall_zero_iff.mpr hv))).1.of_le (by simp))
    (fun v _ hv=>(est v (within (mem_closedBall_zero_iff.mpr hv))).2)
    z (mem_closedBall_zero_iff.mpr zsmall) w (mem_closedBall_zero_iff.mpr wsmall)
  exact ⟨fit z zdom,fit w wdom,by rwa [eq z zdom,eq w wdom] at result⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_each_sufficiently_wide_original_log_sheet_fixed_disks_have_uniformly_small_collar_image
