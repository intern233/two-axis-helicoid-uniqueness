import TwoAxisHelicoid.PaperIsolatedHalfspaceLeafPlanar
import TwoAxisHelicoid.PaperPlanarLeafTangent
import TwoAxisHelicoid.HeightLevelMaximum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A nonnegative physical height on an actual regular leaf is either positive
everywhere or identically zero. Local harmonicity is used in the real
isothermal parameters, with no global orientability requirement. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_affine_height_strong_minimum
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (o:E3) (nn:∀ p:IntrinsicBlowdownLeaf A x,0≤T (p.position-o)) :
    (∀ p:IntrinsicBlowdownLeaf A x,0<T (p.position-o)) ∨ ∀ p:IntrinsicBlowdownLeaf A x,T (p.position-o)=0 := by
  by_cases positive:∀ p:IntrinsicBlowdownLeaf A x,0<T (p.position-o)
  · exact Or.inl positive
  right
  push Not at positive
  obtain ⟨b,bb⟩:=positive
  have zb:T (b.position-o)=0:=le_antisymm bb (nn b)
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_pathConnected reg
  let h:=fun p:IntrinsicBlowdownLeaf A x=>-T (p.position-o)
  have harm (p:IntrinsicBlowdownLeaf A x):HarmonicAt (h ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p):=by
    let e:=chartAt ℂ p
    have data:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ p)).2
    have spatial:=(physical_geometry_of_harmonic_immersion_chart e data (e.map_source (mem_chart_source ℂ p))).1
    have eq:h ∘ e.symm=fun z=> (-T) ((coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm)) z - o):=by
      funext z
      change -T ((e.symm z).position-o)= -T (coordinateToEuclidean (WithLp.ofLp (e.symm z).position)-o)
      exact congrArg (fun y:E3=> -T (y-o)) (surfaceEuclidean_toCartesian _).symm
    rw [show chartAt ℂ p=e from rfl,eq]
    exact (spatial.sub (harmonicAt_const (c:=o))).comp_CLM (-T)
  let e:=chartAt ℂ b
  have src:b∈e.source:=mem_chart_source ℂ b
  have m:IsLocalMax (h ∘ e.symm) (e b):=by
    apply Eventually.of_forall
    intro z
    change -T ((e.symm z).position-o) ≤ -T ((e.symm (e b)).position-o)
    rw [e.left_inv src,zb]
    exact neg_le_neg (nn (e.symm z))
  have plateau:=harmonic_eventually_constant_at_local_max (harm b) m
  have seed:h=ᶠ[𝓝 b] 0:=by
    filter_upwards [e.open_source.mem_nhds src,(e.continuousAt src).eventually plateau] with q hq val
    change h (e.symm (e q))=h (e.symm (e b)) at val
    rw [e.left_inv hq,e.left_inv src] at val
    change h q=0
    exact val.trans (show h b=0 by change -T (b.position-o)=0; rw [zb,neg_zero])
  have all:=analytic_equation_continues_in_local_charts (f:=h)
    (fun p=>⟨chartAt ℂ p,mem_chart_source ℂ p,_root_.HarmonicAt.analyticAt (harm p)⟩) seed
  intro p
  exact neg_eq_zero.mp (all p)

end TwoAxisHelicoid.Paper
