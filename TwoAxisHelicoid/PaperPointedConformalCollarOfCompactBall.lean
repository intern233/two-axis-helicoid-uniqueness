import TwoAxisHelicoid.PaperBoundedPhysicalPlaneCoverDisk
import TwoAxisHelicoid.PaperRegularTruncationOfActualLeaf
import TwoAxisHelicoid.PaperRegularDomainNonpositivePhysicalMetric
import TwoAxisHelicoid.PaperComponentTruncationPlaneCover
import TwoAxisHelicoid.PaperBoundedComponentHarmonicDisk
import TwoAxisHelicoid.PaperInnerBallInTruncationComponent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A single compact intrinsic ball suffices to construct a real pointed
unit-disk cover of a neighborhood of its smaller concentric ball in the
original minimal immersion. Global completeness of the metric is unnecessary. -/
theorem physical_compact_ball_has_actual_pointed_conformal_cover
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T3Space M]
    [PreconnectedSpace M] [SecondCountableTopology M]
    (Y:M→Fin 3→ℝ) (sy:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y) (o:E3)
    (chartgeom:∀ p:M,HarmonicImmersionChart Y (chartAt ℂ p))
    (full:∀ (F:ℂ→M),IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F →
      ∃ e:OpenPartialHomeomorph ℂ ℂ,e.source=univ ∧ (e.target=univ ∨ e.target=ball (0:ℂ) 1) ∧
       e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ ℂ ∧ HarmonicImmersionChart (Y ∘ F) e)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (physical:∀ p v w,g.inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p w))
    (k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (q:M) {R:ℝ} (rp:0<R)
    (compact:IsCompact {w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R+1)}) :
    ∃ (U:Set M) (F:RiemannUnitDisk→M)
        (_loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (inside:∀ z,F z∈U),
        IsCoveringMap (fun z:RiemannUnitDisk=>(⟨F z,inside z⟩:U)) ∧
        F ⟨0,mem_ball_self zero_lt_one⟩=q ∧
        ({w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R)}⊆U) ∧
        ∃ Z:ℂ→E3,(∀ z:RiemannUnitDisk,coordinateToEuclidean (Y (F z))-o=Z z) ∧ ContDiffOn ℝ ∞ Z unitDiskOpen ∧
        (∀ z∈unitDiskOpen,HarmonicAt Z z) ∧
        (∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z)) := by
  let _:LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace ℂ _
  let _:NeZero (Module.finrank ℝ ℂ):=⟨ne_of_gt Module.finrank_pos⟩
  let B:Set M:={w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R+1)}
  obtain ⟨ρ,sr,room,ck,regular⟩:=regular_compact_core_of_conformal_immersed_atlas Y sy (chartAt ℂ) (mem_chart_source ℂ)
    (fun p z hz=>⟨contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hz,
      analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt ((chartgeom p z hz).1 j)),(chartgeom p z hz).2⟩) (K:=B) compact
  let U:TopologicalSpace.Opens M:=⟨{v|0<ρ v},isOpen_lt continuous_const sr.continuous⟩
  let _:LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
  have pq:q∈U:=room (by
    change riemannianEDistOf k q q≤_
    rw [riemannianEDistOf_self]
    exact bot_le)
  let X:=coordinateToEuclidean ∘ Y
  have sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=coordinateToEuclidean.contDiff.contMDiff.comp sy
  have charts(p:M)(z:ℂ)(hz:z∈(chartAt ℂ p).target):=
    physical_geometry_of_harmonic_immersion_chart (chartAt ℂ p) (chartgeom p) hz
  obtain ⟨h,hf,K⟩:=regular_domain_has_complete_nonpositive_physical_metric X sx g physical charts ρ sr U (fun _=>Iff.rfl) ck regular
  obtain ⟨F,loc,j,mark,inF,cf⟩:=component_of_nonpositive_domain_smooth_plane_cover U q pq h hf K
  obtain ⟨P,ld,inside,cv,cent,Z,ph,sc,harm,iso,inj⟩:=bounded_physical_plane_cover_has_pointed_disk Y sy.continuous o
    (connectedComponentIn (U:Set _) q) (closure (U:Set _)) ck
    ((connectedComponentIn_subset _ _).trans subset_closure) F loc j inF cf (full F loc)
  exact ⟨_,P,ld,inside,cv,cent.trans mark,twice_radius_ball_in_marked_component k q rp.le room,Z,ph,sc,harm,iso,inj⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_compact_ball_has_actual_pointed_conformal_cover
