import TwoAxisHelicoid.PaperMaterialPairSecantStability
import TwoAxisHelicoid.PaperMaterialUniformSecantThreshold
import TwoAxisHelicoid.PaperExactOrderedAreaComparison

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology MeasureTheory InnerProductSpace
open scoped Topology ContDiff NormalGraphNorms

/-- A single jet tolerance on the compact parameter region establishes
the full localized inequality on every actual pair, with uniform control
of the physical Hessian by the limiting Jacobi Hessian. -/
theorem compact_weak_chart_physical_stability {Ω K:Set ℂ} (op:IsOpen Ω)
    (kc:IsCompact K) (inside:K⊆Ω) (Y:ℂ→Fin 3→ℝ)
    (geom:∀ z∈Ω,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    {ε:ℝ} (ep:0<ε) :
    let F:=physicalConformalFrame Y
    let A:=fun z=>heightAreaFamily (F z)
    ∃ δ:ℝ,0<δ ∧ ∀ U:Set ℂ,IsOpen U → U⊆K → ∀ u v:ℂ→ℝ,
      ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U →
      PhysicalSheetWeakAreaEquation Y u U → PhysicalSheetWeakAreaEquation Y v U →
      (∀ z∈U,u z<v z ∧ |u z|+‖fderiv ℝ u z‖<δ ∧ |v z|+‖fderiv ℝ v z‖<δ) →
      (∀ z∈U,‖physicalSecantOn F u v z-heightAreaFamilyHessian (F z) 0‖≤ε) ∧
      ∀ χ φ:ℂ→ℝ,ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ⊆U → (∀ z,0≤χ z) →
        ContDiff ℝ ∞ φ →
        let Q:=fun z=>χ z*physicalSecantOn F u v z (graphHeightJet φ z) (graphHeightJet φ z)
        let B:=fun z=>separationFlux (A z) u v z (φ z) (fderiv ℝ χ z)
        Integrable Q ∧ Integrable B ∧ 0≤(∫ z,Q z)+(∫ z,B z) := by
  intro F A
  have cf:=physical_conformal_frame_continuous (U:=Ω) op Y geom
  obtain ⟨δ,dp,est⟩:=physical_secant_pointwise_on_compact op kc inside F cf.1 cf.2
    (lt_min ep (by norm_num : (0:ℝ)<1/2))
  refine ⟨δ,dp,?_⟩
  intro U ou uk u v su sv wu wv tiny
  have ctrl (z:ℂ) (hz:z∈U):=est z (uk hz) u v (tiny z hz).2
  have seg:=fun z (hz:z∈U)=>(ctrl z hz).1
  have cu:ContinuousOn F U:=cf.1.mono (uk.trans inside)
  have g:=fun z (hz:z∈U)=>cf.2 z (inside (uk hz))
  have pu (z:ℂ) (hz:z∈U):0<heightGramFamily (F z) (graphHeightJet u z):=by
    simpa [graphJetSegment] using seg z hz 0 ⟨le_rfl,zero_le_one⟩
  have pv (z:ℂ) (hz:z∈U):0<heightGramFamily (F z) (graphHeightJet v z):=by
    simpa [graphJetSegment] using seg z hz 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨fun z hz=>(ctrl z hz).2.trans (min_le_left _ _),?_⟩
  intro χ φ sc cc sub nn sf
  apply original_pair_localized_secant_stability ou A su sv (fun z hz=>(tiny z hz).1)
    (fun z hz t ht=>physicalNormalGraphArea_smoothAt _ _ _ (seg z hz t ht))
    (continuous_physical_graph_covector ou F cu g su pu) (continuous_physical_graph_covector ou F cu g sv pv)
    (continuous_physical_secant_hessian ou F cu g su sv seg) _ _ sc cc sub nn sf
  · intro z hz a
    apply near_conformal_graph_hessian_slope_nonnegative (K:=heightAreaFamilyHessian (F z) 0)
      _ ((ctrl z hz).2.trans (min_le_right _ _))
    intro b
    simpa [heightAreaFamilyHessian,heightAreaFamily] using physical_normal_graph_hessian_zero
      (F z).1 (F z).2.1 (F z).2.2 (g z hz) ((0:ℝ),b)
  · intro w hw ψ smooth compact supp
    rcases Set.mem_insert_iff.mp hw with h|h
    · subst w
      exact weak_physical_first_variation (Subset.rfl) wu pu smooth compact supp
    · have e:w=v:=Set.mem_singleton_iff.mp h
      subst w
      exact weak_physical_first_variation (Subset.rfl) wv pv smooth compact supp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_weak_chart_physical_stability
