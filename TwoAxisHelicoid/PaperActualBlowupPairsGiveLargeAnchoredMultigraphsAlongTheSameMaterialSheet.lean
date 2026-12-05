import TwoAxisHelicoid.PaperSeparatedOriginalSamplesYieldTwoDisjointControlledIntrinsicBlowupCores
import TwoAxisHelicoid.PaperDilationCenteredDisks
import TwoAxisHelicoid.ThinSlabConformalDisk
import TwoAxisHelicoid.CM4ThmII22
import TwoAxisHelicoid.CM1PropIII11
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem thin_slab_intrinsic_distance_gives_a_short_original_physical_path
    {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M][PreconnectedSpace M]
    {Y:M→Fin 3→ℝ}{V:Set M}{r β:ℝ}(d:ThinSlabVerticalDisk M Y V r β){p q:M}{l:ℝ}(lp:0<l)
    (dist:thinSlabIntrinsicEDist d p q<ENNReal.ofReal l):HasShortPhysicalPath (coordinateToEuclidean ∘ Y) p q l:=by
  let X:=coordinateToEuclidean ∘ Y
  have sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=thinSlabDiskEuclideanSmoothInf d
  have imm:=thinSlab_mfderiv_injective_of_regular (thinSlabDiskEuclideanSmooth d) d.regular
  let g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M:=euclideanMetric.pullback X sm imm
  exact has_short_physical_path_of_intrinsic_distance g X sm (fun _ _=>rfl) p q lp dist

/-- An original curvature center whose physical paths have controlled curvature
has a large CM graph on its own sheet. Its inner circle is connected to the
specified center by a physical path of size three times the curvature scale. -/
theorem original_intrinsic_blowup_pair_produces_its_own_anchored_large_multigraph
    {N:ℕ}{ε:ℝ}(turns:3≤N)(slope:0<ε)(small:ε≤1/1000):
    ∃C₁ C₂ C₃:ℝ,1≤C₁ ∧ 8≤C₂ ∧ 0<C₃ ∧
    ∀(M:Type)[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M][PreconnectedSpace M]
      (Y:M→Fin 3→ℝ)(V:Set M)(r β:ℝ)(d:ThinSlabVerticalDisk M Y V r β)
      (p:M)(ℓ R:ℝ),p∈V → 0<ℓ → surfaceCurvatureScale Y p=C₁/ℓ →
      (∀q:M,HasShortPhysicalPath (coordinateToEuclidean ∘ Y) p q (9*ℓ)→surfaceCurvatureScale Y q≤2*surfaceCurvatureScale Y p) →
      0<R → dist (coordinateToEuclidean (Y p)) 0+R<2*r → 4*C₂*ℓ<R →
      ∃G:ThinSlabPairGraph d p ℓ R N ε C₂ C₃,∃θ:ℝ,G.α<θ ∧ θ<G.α+2*Real.pi*(N:ℝ) ∧
        HasShortPhysicalPath (coordinateToEuclidean ∘ Y) p (G.Ψ ((Real.log ℓ:ℂ)+(θ:ℂ)*I)) (3*ℓ):=by
  obtain ⟨C₁,C₂,C₃,c1,c2,c3,produce⟩:=thin_slab_thm_II_2_2_data_of_propIII11 cm1_prop_III_1_1 N ε 8 turns slope small le_rfl
  refine ⟨C₁,C₂,C₃,c1,c2,c3,?_⟩
  intro M _ _ _ _ _ Y V r β d p ℓ R inside pos scale cap rp room fits
  have pair:ThinSlabPairIII11 d C₁ 8 p ℓ:=⟨inside,pos,scale,fun q close=>cap q
    (thin_slab_intrinsic_distance_gives_a_short_original_physical_path d (by positivity)
      (close.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<9*ℓ)).mpr (by linarith))))⟩
  obtain ⟨G⟩:=produce M Y V r β d p ℓ R pair rp room fits
  obtain ⟨θ,start,finish,near⟩:=G.near_center
  exact ⟨G,θ,start,finish,thin_slab_intrinsic_distance_gives_a_short_original_physical_path d (by positivity)
    (near.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<3*ℓ)).mpr (by linarith)))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.thin_slab_intrinsic_distance_gives_a_short_original_physical_path
#print axioms TwoAxisHelicoid.Paper.original_intrinsic_blowup_pair_produces_its_own_anchored_large_multigraph

