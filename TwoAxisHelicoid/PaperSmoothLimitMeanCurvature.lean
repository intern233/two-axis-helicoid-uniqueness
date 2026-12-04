import TwoAxisHelicoid.PaperExhaustingSmoothStableImmersion
import TwoAxisHelicoid.MinimalSurfaceReparametrization

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2600000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology Metric Complex Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

def planarMeanResidual (q : PlanarJet2 (Fin 3→ℝ)) : ℝ := meanCurvatureNumerator
  (q.2.1 1) (q.2.1 I) (q.2.2 1 1) (q.2.2 1 I) (q.2.2 I I)

theorem planarMeanResidual_continuous : Continuous planarMeanResidual := by
  let D := PlanarJet2 (Fin 3→ℝ)
  have dot {A B : D→Fin 3→ℝ} (ha : Continuous A) (hb : Continuous B) : Continuous (fun q => A q ⬝ᵥ B q) := by
    unfold dotProduct
    exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp ha).mul ((continuous_apply i).comp hb))
  have cross {A B : D→Fin 3→ℝ} (ha : Continuous A) (hb : Continuous B) : Continuous (fun q => A q ⨯₃ B q) := by
    apply continuous_pi
    intro i
    fin_cases i <;> change Continuous (fun q => A q _ * B q _ - A q _ * B q _)
    all_goals exact (((continuous_apply _).comp ha).mul ((continuous_apply _).comp hb)).sub (((continuous_apply _).comp ha).mul ((continuous_apply _).comp hb))
  have a (v : ℂ) : Continuous (fun q : D => q.2.1 v) := (continuous_fst.comp continuous_snd).clm_apply continuous_const
  have b (v w : ℂ) : Continuous (fun q : D => q.2.2 v w) := ((continuous_snd.comp continuous_snd).clm_apply continuous_const).clm_apply continuous_const
  have cn := cross (a 1) (a I)
  exact (((dot (a I) (a I)).mul (dot (b 1 1) cn)).sub ((continuous_const.mul (dot (a 1) (a I))).mul (dot (b 1 I) cn))).add ((dot (a 1) (a 1)).mul (dot (b I I) cn))

/-- Harmonic conformal disks have zero actual mean curvature after every
smooth change of parameters near the point under consideration. -/
theorem PhysicalStableHeightDisk.mean_zero_in_smooth_coordinates {T : E3→L[ℝ]ℝ} (Y : PhysicalStableHeightDisk T)
    {F : ℂ→cm1OpenDisk 1} {z : ℂ} (sf : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) :
    coordinateMeanCurvature (fun w => surfaceCartesianEquiv (Y.X (F w))) z=0 := by
  let X := surfaceCartesianEquiv ∘ Y.X
  let φ := fun w => (F w : ℂ)
  have sm : ContDiffAt ℝ ∞ X (φ z) := surfaceCartesianEquiv.contDiff.contDiffAt.comp (φ z)
    (Y.smooth.contDiffAt ((cm1OpenDisk 1).isOpen.mem_nhds (F z).2))
  have coords := euclidean_coordinate_data_of_harmonic_conformal (Y.harmonic _ (F z).2) (Y.conformal _ (F z).2)
  obtain ⟨equal,orth⟩ := (conformalCoordinateDerivatives_iff_dot (sm.differentiableAt (by simp))).mp coords.2
  have hm := conformal_harmonic_coordinate_mean_curvature_zero
    ((Y.harmonic _ (F z).2).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap) rfl equal.symm orth
  have sφ : ContDiffAt ℝ ∞ φ z := (contMDiff_subtype_val.contMDiffAt.comp z sf).contDiffAt
  exact minimal_surface_reparametrization (sm.of_le (by simp)) (sφ.of_le (by simp)) hm

/-- Preservation of zero mean curvature in genuine physical two-jet limits
of conformally harmonic disk parametrizations. -/
theorem physical_pointed_limit_has_zero_mean {ι : Type*} (l : Filter ι) [l.NeBot]
    {T : E3→L[ℝ]ℝ} (Y : ι→PhysicalStableHeightDisk T) (F : ι→ℂ→cm1OpenDisk 1)
    (localSmooth : ∀ R : ℝ,0<R → ∀ᶠ j in l, ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (F j) (ball (0:ℂ) R))
    {W : ℂ→E3} (sw : ContDiff ℝ ∞ W) (lim : ∀ K : Set ℂ, IsCompact K → ∀ n : ℕ,
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ n (fun z => (Y j).X (F j z))) (iteratedFDeriv ℝ n W) l K) :
    ∀ z, coordinateMeanCurvature (surfaceCartesianEquiv ∘ W) z=0 := by
  intro z
  let Z := fun j w => (Y j).X (F j w)
  let φ := (surfaceCartesianEquiv : E3 → Fin 3 → ℝ)
  let R := ‖z‖+1
  have hz : z ∈ ball (0:ℂ) R := by simp [R]
  have hc := (compact_uniform_two_jet_of_all_derivatives (lim {z} isCompact_singleton)).tendsto_at (mem_singleton z)
  have hi : Continuous (planarMeanResidual ∘ planarJet2Prolongation φ) :=
    planarMeanResidual_continuous.comp (planarJet2Prolongation_smooth surfaceCartesianEquiv.contDiff).continuous
  have ct := hi.continuousAt.tendsto.comp hc
  have zero : ∀ᶠ j in l, (planarMeanResidual ∘ planarJet2Prolongation φ) (jet2 (Z j) z)=0 := by
    filter_upwards [localSmooth R (by dsimp [R]; positivity)] with j sj
    have sc := euclidean_chart_restriction_smooth _ _ (Y j).smooth
    have sz : ContDiffOn ℝ ∞ (Z j) (ball 0 R) := (sc.comp_contMDiffOn sj).contDiffOn
    change planarMeanResidual (planarJet2Prolongation φ (jet2 (Z j) z))=0
    rw [← jet2_composition_is_prolonged_field surfaceCartesianEquiv.contDiff isOpen_ball sz hz]
    exact (coordinateMeanCurvature_zero_iff_numerator _ _).mp ((Y j).mean_zero_in_smooth_coordinates (sj.contMDiffAt (isOpen_ball.mem_nhds hz)))
  have eqz : ((planarMeanResidual ∘ planarJet2Prolongation φ) ∘ fun j => jet2 (Z j) z) =ᶠ[l] fun _ => (0:ℝ) := zero
  have v := tendsto_nhds_unique ct (tendsto_const_nhds.congr' eqz.symm)
  apply (coordinateMeanCurvature_zero_iff_numerator _ _).mpr
  change planarMeanResidual (jet2 (φ ∘ W) z)=0
  rw [jet2_composition_is_prolonged_field surfaceCartesianEquiv.contDiff isOpen_univ sw.contDiffOn (mem_univ z)]
  exact v

#print axioms physical_pointed_limit_has_zero_mean
end TwoAxisHelicoid.Paper

