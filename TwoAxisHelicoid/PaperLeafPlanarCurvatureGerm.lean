import TwoAxisHelicoid.PaperLeafChartCurvatureDensity
import TwoAxisHelicoid.PaperZeroPotentialOpenChartPlane
import TwoAxisHelicoid.PaperActualHalfstableClosedHalfspace
import TwoAxisHelicoid.PaperPatchAffineEquationContinues

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Vanishing of the actual principal-curvature scale on a neighborhood of one regular point forces the entire connected leaf into a single affine plane. Recurrence, incompleteness and the absence of a global choice of normal are all allowed. -/
theorem BlowdownRegularAtlas.flat_curvature_germ_yields_global_affine_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
    ∀ p:IntrinsicBlowdownLeaf A x,(∀ᶠ q in 𝓝 p,surfaceCurvatureScale Y q=0) →
      ∃ (n:Fin 3→ℝ) (d:ℝ),n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=d := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_pathConnected reg
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  try dsimp only
  intro p flat
  let e:=chartAt ℂ p
  let o:=e p
  let W:=Y ∘ e.symm
  have src:p∈e.source:=mem_chart_source ℂ p
  have ht:o∈e.target:=e.map_source src
  have zero:∀ᶠ z in 𝓝 o,surfaceCurvatureScale Y (e.symm z)=0:=by
    have atbase : ∀ᶠ q in 𝓝 (e.symm o),surfaceCurvatureScale Y q=0:=by
      change ∀ᶠ q in 𝓝 (e.symm (e p)),surfaceCurvatureScale Y q=0
      rw [e.left_inv src]
      exact flat
    exact (e.symm.continuousAt ht).eventually atbase
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) zero)
  let V:=ball o r
  have member:e∈atlas ℂ (IntrinsicBlowdownLeaf A x):=chart_mem_atlas ℂ p
  have geom:=(A.intrinsicLeaf_chart_geometry reg e member).2
  have potential (z:ℂ) (hz:z∈V):jacobiPotentialDensity W z=0:=by
    rw [A.chart_jacobi_density_eq_intrinsic_curvature reg e member z (inside hz).1,(inside hz).2]
    ring
  obtain ⟨unit,_,plane⟩:=zero_jacobi_density_on_connected_chart_plane isOpen_ball (convex_ball o r).isPreconnected
    (mem_ball_self rp) (fun z hz=>(geom z (inside hz).1).1) (fun z hz=>(geom z (inside hz).1).2.1)
    (fun z hz=>(geom z (inside hz).1).2.2) potential
  let n:=harmonicChartNormal W o
  let d:=n ⬝ᵥ W o
  let h:=fun q:IntrinsicBlowdownLeaf A x=>n ⬝ᵥ Y q-d
  have seed:h=ᶠ[𝓝 p] 0:=by
    filter_upwards [e.open_source.mem_nhds src,(e.continuousAt src).eventually (ball_mem_nhds o rp)] with q sq bq
    have eq:=plane (e q) bq
    rw [dotProduct_sub] at eq
    change n ⬝ᵥ Y (e.symm (e q))-d=0 at eq
    rw [e.left_inv sq] at eq
    exact eq
  refine ⟨n,d,unit,A.leaf_affine_equation_of_germ reg n d p ?_⟩
  exact seed.mono (fun _ eq=>sub_eq_zero.mp eq)

end TwoAxisHelicoid.Paper
