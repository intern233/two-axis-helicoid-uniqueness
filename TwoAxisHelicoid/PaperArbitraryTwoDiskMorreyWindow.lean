import TwoAxisHelicoid.PaperScaledAnchoredMorreyDisks

noncomputable section
set_option maxHeartbeats 480000
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- For an arbitrary center, a pair of points in distinct components of the
raw exterior ball cuts gives an anchored physical Morrey separator. -/
theorem arbitrary_distinct_exterior_ball_components_yield_anchored_morrey_disks (s:PaperSurface) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃ D:ℝ,0<D ∧ ∀ a:ℝ,0<a → ∀ c:E3,∀ r b tol:ℝ,0<r → r<b → a*D+b≤‖c‖ → 0<tol →
      let Y:=fun p:s.carrier=>a • X p
      ∀ u v:s.carrier, Y u∈ball c r →
        (∀ ρ∈Ioo r b,v∉connectedComponentIn (Y ⁻¹' ball c ρ) u) →
        dist (Y v) c+dist (Y v) (Y u)<r →
        ∃ ρ∈Ioo r b,HasAnchoredMorreySeparator (range Y) c ρ r tol (closedBall (Y v) (dist (Y v) (Y u))) :=by
  intro X
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨D,dp,cuts⟩:=paper_dilated_transverse_disk_cuts_in_every_window s
  refine ⟨D,dp,?_⟩
  intro a ap c r b tol rp rb far tp Y u v xin different room
  obtain ⟨ρ,bounds,tr,disks⟩:=cuts a ap c r b rp rb far
  let V:=Y ⁻¹' ball c ρ
  let U:=connectedComponentIn V u
  have win:u∈V:=ball_subset_ball bounds.1.le xin
  have out:v∉U:=different ρ bounds
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have cY:Continuous Y:=(continuous_const (y:=a)).smul cx
  have vopen:IsOpen V:=isOpen_ball.preimage cY
  let Vo:TopologicalSpace.Opens s.carrier:=⟨U,vopen.connectedComponentIn⟩
  have inc:MapsTo Y Vo (ball c ρ):=fun p hp=>(connectedComponentIn_subset V u hp : p∈V)
  obtain ⟨edge,Dc,interior⟩:=disks u (show a • X u∈ball c ρ from win)
  let ss:=s.scale a ap
  let Ys:=fun p:s.carrier=>a • s.position p
  have same:coordinateToEuclidean ∘ Ys=Y:=funext fun p=>map_smul _ _ _
  have reg:∀ p,RegularImmersionChart Ys (chartAt ℂ p):=ss.regular_charts
  have em:IsClosedEmbedding Ys:=ss.closedEmbedding
  have mc:∀ p,coordinateMeanCurvature (Ys ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0:=ss.minimal
  have transv:∀ q:s.carrier,dist (coordinateToEuclidean (Ys q)) c=ρ → ∃ p:s.carrier,q∈(chartAt ℂ p).source ∧ ∃ v:ℂ,
      inner ℝ (coordinateToEuclidean (fderiv ℝ (Ys ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v)) (c-coordinateToEuclidean (Ys q))≠0:=by
    intro q hq
    have eq:coordinateToEuclidean (Ys q)=Y q:=congrFun same q
    rw [eq] at hq ⊢
    exact tr q hq
  have inc':MapsTo (coordinateToEuclidean ∘ Ys) Vo (ball c ρ):=by rw [same];exact inc
  have edge':∀ v∈frontier (Vo:Set s.carrier),(coordinateToEuclidean ∘ Ys) v∈sphere c ρ:=by rw [same];exact edge
  have room':dist ((coordinateToEuclidean ∘ Ys) v) c+dist ((coordinateToEuclidean ∘ Ys) v) ((coordinateToEuclidean ∘ Ys) u)<r:=by
    rw [same];exact room
  refine ⟨ρ,bounds,?_⟩
  rw [←same]
  exact anchored_two_disk_stable_separator (Y:=Ys) (c:=c) (R:=ρ) (B:=r) (tol:=tol) em reg mc bounds.1 tp transv
    Vo inc' edge' Dc interior (p₁:=u) (p₂:=v) (mem_connectedComponentIn win) out room' (fun p _=>PathConnectedSpace.joined _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrary_distinct_exterior_ball_components_yield_anchored_morrey_disks
