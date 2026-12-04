import TwoAxisHelicoid.PaperFiniteDiskPhysicalDistance
import TwoAxisHelicoid.HolomorphicDiskCover
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.OpenSubtype
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ContMDiff.OpenSubtype

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology Metric Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold NNReal ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The distance in physical disk coordinates, including its exact values on the subtype, compact finite R-sublevel and local reciprocal-density slope. -/
theorem canonical_disk_finite_physical_distance
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) RiemannUnitDisk) {R:ℝ} (rn:0≤R)
    (compact:IsCompact {q:RiemannUnitDisk|riemannianEDistOf g ⟨0,mem_ball_self zero_lt_one⟩ q≤ENNReal.ofReal R})
    {h:ℂ→ℝ} (regular:∀ z∈ball (0:ℂ) 1,AnalyticAt ℝ h z ∧ 0<h z)
    (coef:∀ q:RiemannUnitDisk,∀ v:ℂ,Real.sqrt (g.inner q v v)=(h q)⁻¹*‖v‖):
    ∃ D:ℂ→ℝ,(∀ q:RiemannUnitDisk,D q=(riemannianEDistOf g ⟨0,mem_ball_self zero_lt_one⟩ q).toReal) ∧
      IsCompact {z:ℂ|z∈ball (0:ℂ) 1 ∧ D z≤R} ∧
      ∀ z∈ball (0:ℂ) 1,∃ O∈𝓝 z,∀ x∈O,∀ y∈O,dist (D x) (D y)≤(2/h z)*dist x y := by
  let _ : Nonempty RiemannUnitDisk := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
  let _ : PreconnectedSpace RiemannUnitDisk := Subtype.preconnectedSpace (convex_ball (0:ℂ) 1).isPreconnected
  let _ : LocallyCompactSpace RiemannUnitDisk := unitDiskOpen.isOpen.locallyCompactSpace
  let _ : SigmaCompactSpace RiemannUnitDisk := sigmaCompactSpace_of_locallyCompact_secondCountable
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
  have start:c.symm 0=(⟨0,mem_ball_self zero_lt_one⟩:RiemannUnitDisk):=Subtype.ext (inv 0 (tar ▸ mem_ball_self zero_lt_one))
  have compactBall:IsCompact {q:RiemannUnitDisk|riemannianEDistOf g (c.symm 0) q≤ENNReal.ofReal R}:=by rw [start];exact compact
  obtain ⟨proper,length⟩:=fcs_actual_finite_disk_distance g c src tar rn compactBall smooth (fun z hz=>(regular z (tar ▸ hz)).2) (fun z hz v=>by rw [tangent z hz,coef,inv z hz])
  let D:=fun z:ℂ=>(riemannianEDistOf g (c.symm 0) (c.symm z)).toReal
  refine ⟨D,fun q=>?_,proper,?_⟩
  · dsimp only [D]
    rw [start,show c.symm (q:ℂ)=q from Subtype.ext (inv q (tar ▸ q.property))]
  · intro z u
    have hp := (regular z u).2
    have halfBound : ∀ᶠ w in 𝓝 z, h z/2<h w :=
      (regular z u).1.continuousAt.tendsto (Ioi_mem_nhds (half_lt_self hp))
    have hN : ∀ᶠ w in 𝓝 z, w∈ball (0:ℂ) 1 ∧ h z/2<h w :=
      (show ∀ᶠ w in 𝓝 z, w∈ball (0:ℂ) 1 from isOpen_ball.mem_nhds u).and halfBound
    obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨ball z δ,ball_mem_nhds z dp,?_⟩
    intro x hx y hy
    apply length x (near hx).1 y (near hy).1
    intro w hw
    have small := near ((convex_ball z δ).segment_subset hx hy hw)
    have pos := (half_pos hp).trans small.2
    rw [inv_eq_one_div,div_le_div_iff₀ pos hp]
    linarith [small.2]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.canonical_disk_finite_physical_distance
