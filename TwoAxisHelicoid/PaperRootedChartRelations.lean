import TwoAxisHelicoid.PaperRootedOriginalChartSheet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped unitInterval

def MaterialTrackOrder {ι : Type*} {o : ℂ} {Ω : Set ℂ} (G : MaterialDiskRoutes ι o Ω)
    (H : ℂ→Set ℝ) (δ : ℝ) : Prop :=
  ∀ γ : C(unitInterval,ℂ), (∀ t,γ t∈G.compactRegion) → ∀ u v : unitInterval→ℝ,
    Continuous u → Continuous v → (∀ t, |u t|<δ ∧ |v t|<δ) →
    (∀ t,u t∈H (γ t)) → (∀ t,v t∈H (γ t)) →
    (u 0=v 0 → u=v) ∧ (u 0<v 0 → ∀ t,u t<v t)

namespace RootedOriginalChartSheet
variable {ι : Type*} {o : ℂ} {Ω : Set ℂ} {G : MaterialDiskRoutes ι o Ω}
    {H : ℂ→Set ℝ} {δ : ℝ} {P : ι→(ℂ→ℝ)→Prop}

/-- Strict order of root labels gives strict order on the entire physical
disk, independently of any ordering chosen at chart centers. -/
theorem ordered_throughout {a b : ℝ} {i : ι}
    (f : RootedOriginalChartSheet G H δ P a i) (g : RootedOriginalChartSheet G H δ P b i)
    (order : MaterialTrackOrder G H δ) (lt : a<b) : ∀ z∈G.disk i, f.height z<g.height z := by
  have beginRoot : f.route 0<g.route 0 := by rwa [f.start,g.start]
  have travel := (order (G.root i).toContinuousMap (G.root_mem i) f.route g.route
    f.route.continuous g.route.continuous
    (fun t=>⟨(f.on_route t).2,(g.on_route t).2⟩)
    (fun t=>(f.on_route t).1) (fun t=>(g.on_route t).1)).2 beginRoot 1
  have center : G.center i ∈ G.disk i := mem_ball_self (G.positive i)
  have conn : IsPathConnected (G.disk i):=(convex_ball _ _).isPathConnected ⟨_,center⟩
  exact (material_chart_overlap_order H δ order conn (fun _ hz=>G.disk_mem hz)
    f.height g.height f.continuous_height g.continuous_height
    (fun y hy=>⟨(f.on_disk y hy).2,(g.on_disk y hy).2⟩)
    (fun y hy=>⟨(f.on_disk y hy).1,(g.on_disk y hy).1⟩) center).2
      (by rwa [←f.center,←g.center])

/-- The difference of root ranks recorded by a material return loop
identifies the two actual local graphs throughout the overlap. -/
theorem transport_across {a b : ℝ} (e : G.Edge)
    (f : RootedOriginalChartSheet G H δ P a e.val.1)
    (g : RootedOriginalChartSheet G H δ P b e.val.2)
    (order : MaterialTrackOrder G H δ) (h : C(unitInterval,ℝ))
    (first : h 0=a) (last : h 1=b)
    (returned : ∀ t, h t∈H (G.loop e t) ∧ |h t|<δ) :
    EqOn f.height g.height (G.disk e.val.1 ∩ G.disk e.val.2) :=
  physical_chart_return_identifies_overlap (fun _ hz=>G.disk_mem hz) (fun _ hz=>G.disk_mem hz)
    (G.overlap_connected e) (G.seam_mem e) H δ order
    (G.root e.val.1) (G.localPath e.val.1 (G.seam e) (G.seam_mem e).1)
    (G.root e.val.2) (G.localPath e.val.2 (G.seam e) (G.seam_mem e).2)
    (G.root_mem _) (G.root_mem _) (G.localPath_mem _ _ _) (G.localPath_mem _ _ _)
    f.route g.route h f.on_route g.on_route returned (f.start.trans first.symm) (g.start.trans last.symm)
    f.height g.height f.continuous_height g.continuous_height f.on_disk g.on_disk f.center g.center

end RootedOriginalChartSheet
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RootedOriginalChartSheet.ordered_throughout
#print axioms TwoAxisHelicoid.Paper.RootedOriginalChartSheet.transport_across
