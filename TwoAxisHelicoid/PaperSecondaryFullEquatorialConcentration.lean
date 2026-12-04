import TwoAxisHelicoid.PaperCountableFlatDiskCenterSelection
import TwoAxisHelicoid.PaperFlatMaterialDiskRecentering
import TwoAxisHelicoid.PaperGrowingFlatDisksForcePhysicalConcentration
import TwoAxisHelicoid.PaperFlatDisksGiveFixedSecondaryNormalFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Definition phrased entirely on the original embedded surface, before any
secondary blowdown atlas has been extracted. -/
def originalScalesRegularConcentrationPlane (s:PaperSurface) (β:ℕ→ℝ) (n:E3):Prop:=
  ∀x:E3,x≠0→inner ℝ x n=0→
    (∃δ>0,∃C:ℝ,∀ᶠ i in atTop,∀p:s.carrier,dist (β i • coordinateToEuclidean (s.position p)) x<δ→
      surfaceCurvatureScale (fun t=>β i • s.position t) p≤C) ∧
    x∈areaConcentrationSet (s.rescaledPhysicalArea β) atTop ∧
    ∀ε>0,∀k:ℕ,∀ᶠ i in atTop,∃T:Finset ℝ,T.card=k ∧ ∀u∈T,|u|<ε ∧ x+u • n∈range (fun p=>β i • coordinateToEuclidean (s.position p))

theorem originalScalesRegularConcentrationPlane.subsequence {s:PaperSurface} {β:ℕ→ℝ} {n:E3}
    (h:originalScalesRegularConcentrationPlane s β n) {φ:ℕ→ℕ} (inc:StrictMono φ):
    originalScalesRegularConcentrationPlane s (β ∘ φ) n:=by
  intro x xn plane
  obtain ⟨⟨δ,pos,C,curv⟩,area,fib⟩:=h x xn plane
  exact ⟨⟨δ,pos,C,inc.tendsto_atTop.eventually curv⟩,fun U hu=>(area U hu).comp inc.tendsto_atTop,
    fun ε ep k=>inc.tendsto_atTop.eventually (fib ε ep k)⟩

theorem selected_secondary_events_force_entire_regular_concentration_plane
    (s:PaperSurface) {a:ℕ→ℝ} {k:ℕ→ℕ} {Z:ℕ→E3} {n:E3} (unit:‖n‖=1)
    (radius:∀i,0<‖Z i‖) (high:Tendsto (fun i=>‖Z i‖) atTop atTop)
    (bp:∀i,0<a (k i)/‖Z i‖) (small:Tendsto (fun i=>a (k i)/‖Z i‖) atTop (𝓝 0))
    (row:∀i,equatorialSecondaryDiskEvent s a unit i (Z i) (k i)):
    originalScalesRegularConcentrationPlane s (fun i=>a (k i)/‖Z i‖) n:=by
  intro x xn orth
  let β:=fun i=>a (k i)/‖Z i‖
  have width:Tendsto (fun i=>‖Z i‖⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp high
  obtain ⟨m,vn,close⟩:=physicalPlaneDenseCenter_covers_punctured_plane unit xn orth
  let v:=physicalPlaneDenseCenter unit m
  let r:=(‖v‖/4-dist x v)/2
  have rp:0<r:=by dsimp [r,v];linarith only [close]
  have room:r+dist x v<‖v‖/4:=by dsimp [r,v];linarith only [close]
  have fam:∀ᶠ i in atTop,Nonempty (PhysicalPlanarDiskFamily (fun t=>β i • coordinateToEuclidean (s.position t)) x unit r ‖Z i‖⁻¹ (i+2)):=by
    filter_upwards [eventually_ge_atTop m] with i large
    obtain ⟨F⟩:=row i (radius i) (⟨m,by omega⟩:Fin (i+1)) vn
    have cont:Continuous (fun t=>β i • coordinateToEuclidean (s.position t)):=(continuous_const_smul _).comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
    exact ⟨F.recenter cont (orth.trans (physicalPlaneDenseCenter_zero unit m).symm) room⟩
  have center:Tendsto (fun _:ℕ=>x) atTop (𝓝 x):=tendsto_const_nhds
  refine ⟨raw_flat_material_disks_control_all_nearby_curvature s bp small xn center width rp fam,
    growing_flat_material_disks_force_physical_area_concentration s bp small xn center width rp tendsto_id fam,?_⟩
  intro ε ep b
  filter_upwards [fam,width.eventually (gt_mem_nhds ep),eventually_ge_atTop b] with i ⟨F⟩ tight large
  have inj:Injective (fun t=>β i • coordinateToEuclidean (s.position t)):=fun p q eq=>
      s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective ((smul_right_injective E3 (bp _).ne') eq))
  obtain ⟨T,card,hit⟩:=F.fixed_normal_fiber_hits inj rfl (by simpa only [dist_self] using rp) b (by omega)
  exact ⟨T,card,fun t ht=>⟨((hit t ht).1).trans tight,(hit t ht).2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalScalesRegularConcentrationPlane.subsequence
#print axioms TwoAxisHelicoid.Paper.selected_secondary_events_force_entire_regular_concentration_plane
