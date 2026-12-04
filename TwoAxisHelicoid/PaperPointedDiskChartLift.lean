import TwoAxisHelicoid.HolomorphicDiskCover
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Topology Metric
open scoped Topology

/-- A genuine injective disk chart centered over a marked point lifts, with
its prescribed center, to any disk covering of an open part containing that
chart. The lift remains injective even when the global projection is many-to-one. -/
theorem pointed_chart_lifts_to_covering_disk {M:Type*} [TopologicalSpace M]
    {r:ℝ} (rp:0<r) {U:Set M} {F:RiemannUnitDisk→M} (inside:∀ z,F z∈U)
    (cover:IsCoveringMap (fun z:RiemannUnitDisk=>(⟨F z,inside z⟩:U)))
    {c:ℂ→M} (cc:ContinuousOn c (ball 0 r)) (inj:InjOn c (ball 0 r))
    (into:MapsTo c (ball 0 r) U) (center:F ⟨0,mem_ball_self zero_lt_one⟩=c 0):
    ∃ f:ℂ→ℂ,ContinuousOn f (ball 0 r) ∧ InjOn f (ball 0 r) ∧ f 0=0 ∧
      (∀ z∈ball (0:ℂ) r,f z∈unitDiskOpen) ∧
      ∀ z (_hz:z∈ball (0:ℂ) r),∀ q:RiemannUnitDisk,(q:ℂ)=f z→F q=c z := by
  classical
  let V:=ball (0:ℂ) r
  let _ : ContractibleSpace V:=(convex_ball (0:ℂ) r).contractibleSpace ⟨0,mem_ball_self rp⟩
  let _ : LocallyPathConnectedSpace V:=isOpen_ball.locallyPathConnectedSpace
  let φ:C(V,U):=⟨fun z=>⟨c z,into z.property⟩,cc.domRestrict.subtype_mk _⟩
  let e:RiemannUnitDisk:=⟨0,mem_ball_self zero_lt_one⟩
  let v:V:=⟨0,mem_ball_self rp⟩
  obtain ⟨G,⟨base,lift⟩,_⟩:=cover.existsUnique_continuousMap_lifts φ v e (Subtype.ext center)
  let f:=fun z:ℂ=>if hz:z∈V then ((G ⟨z,hz⟩):ℂ) else 0
  have feq (z:ℂ)(hz:z∈V):f z=(G ⟨z,hz⟩:ℂ):=dite_eq_left hz
  have project(z:ℂ)(hz:z∈V):F (G ⟨z,hz⟩)=c z:=congrArg Subtype.val (congrFun lift ⟨z,hz⟩)
  refine ⟨f,?_,?_,(feq 0 (mem_ball_self rp)).trans (congrArg Subtype.val base),?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp G.continuous).congr (fun z=> (feq z z.property).symm)
  · intro x hx y hy equal
    rw [feq x hx,feq y hy] at equal
    exact inj hx hy ((project _ hx).symm.trans ((congrArg F (Subtype.ext equal)).trans (project _ hy)))
  · intro z hz;rw [feq z hz];exact (G ⟨z,hz⟩).property
  · intro z hz q eq
    exact (congrArg F (Subtype.ext (eq.trans (feq z hz)))).trans (project z hz)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.pointed_chart_lifts_to_covering_disk
