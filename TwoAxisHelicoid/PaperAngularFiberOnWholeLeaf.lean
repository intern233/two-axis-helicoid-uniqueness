import TwoAxisHelicoid.PaperActualLeafIntrinsicConnected
import TwoAxisHelicoid.PaperIdealFiberLocalPathTransport
import TwoAxisHelicoid.PaperActualLeafInducedMetric


noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- Infinite physical multiplicity on one regular blowdown point holds at every point
of its entire genuine leaf, in the canonical normal to that point. -/
theorem BlowdownRegularAtlas.ideal_angular_fiber_everywhere_on_actual_leaf
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {u₀:ℂ} {tags:Set ℂ→Set s.carrier}
    {x:E3} (reg:x∈L \ S) (ctrl:∀y∈A.leaf x,PhysicalIdealAngleControl a l y u₀ tags) :
    A.HasIdealAngularNormalFiber u₀ tags x → ∀y∈A.leaf x,A.HasIdealAngularNormalFiber u₀ tags y:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_pathConnected reg
  let P:=fun q:IntrinsicBlowdownLeaf A x=>A.HasIdealAngularNormalFiber u₀ tags q.position
  have loc(q:IntrinsicBlowdownLeaf A x):∀ᶠ v in 𝓝 q,P q ↔ P v:=by
    let e:=chartAt ℂ q
    have qs:q∈e.source:=mem_chart_source ℂ q
    obtain ⟨ρ,positive,controls⟩:=ctrl q.position q.mem_leaf
    let X:=coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm)
    have geom:=A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ q)
    have mid:e q∈e.target:=e.map_source qs
    have cx:ContinuousAt X (e q):=coordinateToEuclidean.continuous.continuousAt.comp (geom.1 _ mid).1.continuousAt
    have xq:X (e q)=q.position:=by
      change coordinateToEuclidean (surfaceCartesianEquiv ((e.symm (e q)).position))=q.position
      rw [e.left_inv qs,surfaceEuclidean_toCartesian]
    have good:X ⁻¹' ball q.position (ρ/2)∈𝓝 (e q):=cx.preimage_mem_nhds (xq.symm ▸ ball_mem_nhds _ (half_pos positive))
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds mid) good)
    let U:=ball (e q) r
    have inside:U⊆e.target:=fun z hz=>(sub hz).1
    have qq:e q∈U:=mem_ball_self rp
    have sf(z:ℂ)(hz:z∈U):ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e.symm z:=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) (inside hz)
    have move(u v:IntrinsicBlowdownLeaf A x)(us:u∈e.source)(vs:v∈e.source)(hu:e u∈U)(hv:e v∈U):P u→P v:=by
      obtain ⟨γ,path⟩:=((convex_ball (e q) r).isPathConnected ⟨e u,hu⟩).joinedIn (e u) hu (e v) hv
      have go:=A.angular_normal_fiber_continues_in_short_leaf_parameter hN_cont hN_unit hN_perp hfiner regular hits outside reg
        e.symm U isOpen_ball sf (fun z h=>geom.1 z (inside h)) γ.toContinuousMap path q.position ρ positive (fun t=>(sub (path t)).2) (fun W nw=>by
          obtain ⟨V,nv,apply⟩:=controls W nw
          exact ⟨V,nv,apply ρ positive le_rfl⟩)
      intro initial
      have g0:(e.symm (γ 0))=u:=by rw [γ.source,e.left_inv us]
      have g1:(e.symm (γ 1))=v:=by rw [γ.target,e.left_inv vs]
      have st:A.HasIdealAngularNormalFiber u₀ tags (e.symm (γ.toContinuousMap 0)).position:=g0.symm ▸ initial
      have en:=go st 1
      change A.HasIdealAngularNormalFiber u₀ tags (e.symm (γ 1)).position at en
      exact g1 ▸ en
    have near:∀ᶠ v in 𝓝 q,e v∈U:=e.continuousAt qs (ball_mem_nhds _ rp)
    filter_upwards [e.open_source.mem_nhds qs,near] with v vs hv
    exact ⟨move q v qs vs qq hv,move v q vs qs hv qq⟩
  intro first y hy
  let T: Set (IntrinsicBlowdownLeaf A x):={q|P q}
  have op:IsOpen T:=isOpen_iff_mem_nhds.mpr (fun q h=>(loc q).mono fun v eq=>eq.mp h)
  have cop:IsOpen Tᶜ:=isOpen_iff_mem_nhds.mpr (fun q h=>(loc q).mono fun v eq hv=>h (eq.mpr hv))
  have sur:T=univ:=(show IsClopen T from ⟨isOpen_compl_iff.mp cop,op⟩).eq_univ ⟨⟨x,A.mem_leaf_self x⟩,first⟩
  have hm:(⟨y,hy⟩:IntrinsicBlowdownLeaf A x)∈T:=sur ▸ mem_univ _
  exact hm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.ideal_angular_fiber_everywhere_on_actual_leaf
