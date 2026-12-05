import TwoAxisHelicoid.PaperEveryOriginalSheetInOneFullThinBandAlongARegularPlanePathProjectsTransversely
import TwoAxisHelicoid.PaperEveryFixedPhysicalPathInARegularFlatLevelHasUniformActualSeededNormalLifts
import TwoAxisHelicoid.PaperReversingABasedMaterialPetalExactlyNegatesItsReturnHeightAtAReflectedFiber
import TwoAxisHelicoid.PaperScaledPhysicalChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

private theorem material_path_from_continuous_physical_heights
    {M : Type*} [TopologicalSpace M] (Y : M → E3) (emb : IsClosedEmbedding Y)
    (β : C(unitInterval,E3)) (h : C(unitInterval,ℝ)) (m : E3)
    (hit : ∀ t, β t + h t • m ∈ range Y) :
    ∃ G : C(unitInterval,M), ∀ t, Y (G t) = β t + h t • m := by
  choose G hG using hit
  have cG : Continuous G := emb.isEmbedding.continuous_iff.mpr
    ((β.continuous.add (h.continuous.smul continuous_const)).congr (fun t => (hG t).symm))
  exact ⟨⟨G,cG⟩,hG⟩

/-- Forward and backward material lifts of the actual projected loop, with
the same prescribed zero-height seed. The signed return heights are opposite
in a reflection-symmetric base fiber. -/
theorem forward_and_backward_true_material_lifts_of_a_regular_plane_loop_have_opposite_return_heights
    (s : PaperSurface) {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∈ V →
      surfaceCurvatureScale (fun q => a i • s.position q) p ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ i in atTop, ∃ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∉ V)
    {m : E3} {c : ℝ} (flat : IsFlatBlowdownPlane A m c)
    (X : ℂ → E3) (smooth : ContDiff ℝ ∞ X) (γ : C(unitInterval,ℂ)) (loop : γ 1 = γ 0)
    (plane : ∀ t, inner ℝ (X (γ t)) m = c ∧ X (γ t) ∉ S) {ε : ℝ} (ep : 0 < ε) :
    let Z := fun i (p : s.carrier) => a i • coordinateToEuclidean (s.position p)
    ∀ᶠ i in (l : Filter ℕ), ∀ p : s.carrier, Z i p = X (γ 0) →
      (∀ b : ℝ, X (γ 0) + b • m ∈ range (Z i) → X (γ 0) + (-b) • m ∈ range (Z i)) →
      ∃ G F : C(unitInterval,s.carrier), ∃ u w : C(unitInterval,ℝ),
        G 0 = p ∧ F 0 = p ∧ u 0 = 0 ∧ w 0 = 0 ∧ u 1 = -(w 1) ∧
        inner ℝ m (N (coordinateToEuclidean (s.position p))) ≠ 0 ∧
        ∀ t, |u t| < ε ∧ |w t| < ε ∧ Z i (G t) = X (γ t) + u t • m ∧
          Z i (F t) = X (γ (unitInterval.symm t)) + w t • m := by
  intro Z
  let β : C(unitInterval,E3) := ⟨fun t => X (γ t),smooth.continuous.comp γ.continuous⟩
  let rev : C(unitInterval,unitInterval) := ⟨unitInterval.symm,unitInterval.continuous_symm⟩
  let β' := β.comp rev
  have compact : IsCompact (range β) := isCompact_range β.continuous
  obtain ⟨δ,dp,band⟩ := the_original_normal_is_transverse_throughout_a_uniform_band_over_any_compact_regular_flat_set
    s normal finer A regular hits outside flat compact (by rintro _ ⟨t,rfl⟩; exact plane t)
  obtain ⟨nc,unit,orth⟩ := original_geometric_normal_in_physical_chart s rfl normal
  let cut := min ε δ
  have cp : 0 < cut := lt_min ep dp
  have go := actual_original_normal_fibers_lift_any_prescribed_physical_path_of_one_regular_flat_level
    s _ nc unit orth finer A regular hits outside flat
  obtain ⟨d,dd,fw⟩ := go β plane cut cp
  obtain ⟨e,ee,bw⟩ := go β' (fun t => plane (unitInterval.symm t)) cut cp
  filter_upwards [fw,bw,band] with i forward backward ang
  intro p start symmetry
  have bz : β' 0 = β 0 := by change X (γ (unitInterval.symm 0)) = X (γ 0); rw [unitInterval.symm_zero,loop]
  have seed : β 0 + (0:ℝ) • m ∈ range (Z i) := by simpa only [zero_smul,add_zero] using (show β 0 ∈ range (Z i) from ⟨p,start⟩)
  obtain ⟨u,u0,hu⟩ := forward 0 (by simpa using dd) seed
  obtain ⟨w,w0,hw⟩ := backward 0 (by simpa using ee) (bz.symm ▸ seed)
  let v := w.comp rev
  have v1 : v 1 = 0 := by change w (unitInterval.symm 1) = 0; rw [unitInterval.symm_one,w0]
  have hv (t : unitInterval) : |v t| < cut ∧ β t + v t • m ∈ range (Z i) := by
    have h := hw (unitInterval.symm t)
    change |w (unitInterval.symm t)| < cut ∧ β (unitInterval.symm (unitInterval.symm t)) + w (unitInterval.symm t) • m ∈ range (Z i) at h
    rwa [unitInterval.symm_symm] at h
  have emb : IsClosedEmbedding (Z i) := (Homeomorph.smulOfNeZero (a i) (A.positive i).ne').isClosedEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have opposite := reversing_a_based_material_loop_negates_its_endpoint_on_a_reflection_symmetric_height_fiber
    (Ω:=univ) isOpen_univ X (fun _ => m) (Z i) _ emb smooth.contDiffOn contDiffOn_const nc
    (scaled_original_surface_smooth_normal_chart s orth (A.positive i)) γ loop (fun _ => mem_univ _) symmetry u v u0 v1
    (fun t => (hu t).2) (fun t => (hv t).2) (by
      intro t b between q hit
      apply ang (β t) (mem_range_self t) b _ q hit
      have uc := abs_lt.mp ((hu t).1.trans_le (min_le_right ε δ))
      have vc := abs_lt.mp ((hv t).1.trans_le (min_le_right ε δ))
      exact abs_lt.mpr ⟨(lt_min uc.1 vc.1).trans_le between.1,between.2.trans_lt (max_lt uc.2 vc.2)⟩)
  obtain ⟨G,hG⟩ := material_path_from_continuous_physical_heights (Z i) emb β u m (fun t => (hu t).2)
  obtain ⟨F,hF⟩ := material_path_from_continuous_physical_heights (Z i) emb β' w m (fun t => (hw t).2)
  refine ⟨G,F,u,w,emb.injective ?_,emb.injective ?_,u0,w0,?_,?_,fun t =>
    ⟨(hu t).1.trans_le (min_le_left ε δ),(hw t).1.trans_le (min_le_left ε δ),hG t,hF t⟩⟩
  · rw [hG,u0,zero_smul,add_zero]; exact start.symm
  · rw [hF,w0,zero_smul,add_zero,bz]; exact start.symm
  · simpa only [v,ContinuousMap.comp_apply,rev,ContinuousMap.coe_mk,unitInterval.symm_zero] using opposite
  · exact ang (β 0) (mem_range_self 0) 0 (by simpa using dp) p (by rw [zero_smul,add_zero]; exact start.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.forward_and_backward_true_material_lifts_of_a_regular_plane_loop_have_opposite_return_heights
