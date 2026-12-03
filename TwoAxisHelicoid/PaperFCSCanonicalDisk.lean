import TwoAxisHelicoid.PaperFCSActualCompleteDisk
import TwoAxisHelicoid.HolomorphicDiskCover
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.OpenSubtype
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ContMDiff.OpenSubtype

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology Metric Manifold Bundle Laplacian
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold NNReal ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The parameter disk has its inherited locally compact topology. -/
instance fcsUnitDiskLocallyCompact : LocallyCompactSpace RiemannUnitDisk :=
  unitDiskOpen.isOpen.locallyCompactSpace

/-- Canonical parameter disk version: the metric, completeness, and
its ordinary conformal coefficient are the sole geometric inputs. -/
theorem fcs_negative_test_on_canonical_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) RiemannUnitDisk) (complete : RiemannianMetricComplete g)
    {h : ℂ→ℝ} (regular : ∀ z∈ball (0:ℂ) 1, AnalyticAt ℝ h z ∧ 0<h z)
    (coef : ∀ q : RiemannUnitDisk, ∀ v : ℂ, Real.sqrt (g.inner q v v)=(h q)⁻¹*‖v‖) :
    ∃ f : ℂ→ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f⊆ball (0:ℂ) 1 ∧
      (∫ z,planeGradientSq f z+(Δ (fun w=>Real.log (h w))) z*(f z)^2)<0 := by
  let _ : Nonempty RiemannUnitDisk := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
  let _ : PreconnectedSpace RiemannUnitDisk := Subtype.preconnectedSpace (convex_ball (0:ℂ) 1).isPreconnected
  let c := unitDiskOpen.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : RiemannUnitDisk→ℂ)
  have src : c.source=univ := rfl
  have tar : c.target=ball (0:ℂ) 1 := calc
    c.target = range (Subtype.val : RiemannUnitDisk→ℂ) :=
      unitDiskOpen.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target _
    _ = (unitDiskOpen : Set ℂ) := Subtype.range_coe
    _ = ball (0:ℂ) 1 := rfl
  have inv (z : ℂ) (u : z∈c.target) : (c.symm z:ℂ)=z := c.right_inv u
  have smooth : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 c.symm c.target := by
    intro z u
    apply (DifferentialGeometry.Manifold.contMDiffWithinAt_subtypeVal_comp_iff (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) unitDiskOpen c.symm c.target z).mp
    apply contMDiffWithinAt_id.congr
    · intro w hw
      exact inv w hw
    · exact inv z u
  have tangent (z : ℂ) (u : z∈c.target) (v : ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm z v=v := by
    have ev : (fun w => (c.symm w:ℂ)) =ᶠ[𝓝 z] id :=
      mem_of_superset (c.open_target.mem_nhds u) (fun w hw=>inv w hw)
    rw [←mfderiv_subtypeVal_comp c.symm z,mfderiv_eq_fderiv,ev.fderiv_eq]
    simp
    rfl
  obtain ⟨f,sf,cf,supp,neg⟩ := fcs_negative_test_of_complete_disk_chart g complete c src tar smooth
    (fun z u => regular z (tar ▸ u)) (fun z u v=>by rw [tangent z u,coef,inv z u])
  exact ⟨f,sf,cf,tar ▸ supp,neg⟩

end TwoAxisHelicoid.Paper
