import TwoAxisHelicoid.PaperOnEveryCurvatureRegularGenuinePossiblyNonflatCenteredLimitDiskTrueRiemannianAreaConcentrationIsExactlyUnboundedOriginalMultiplicityOnTheExactNormalFiber
import TwoAxisHelicoid.PaperTangentDiskBoundsPhysicalComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace
/-- One centered observation radius works for every near seed and captures
its whole material component inside the inner eighth of the very same
tangent graph. This keeps the sheet fixed when the observation point moves. -/
theorem every_near_original_seed_in_a_regular_centered_observation_window_has_its_entire_clipped_component_trapped_in_the_inner_eighth_of_its_own_uniform_tangent_graph
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Filter ℕ}(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(x:E3):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    (∃R>0,∃B:ℝ,∀ᶠ i in l,∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    ∃B D ρ:ℝ,0<D ∧ 0<ρ ∧ ∀ᶠ i in l,∀p:s.carrier,dist (Z i p) x<ρ →
      ∃G:UniformTangentGraph (fun v=>b i • s.position v) N p B D,
        connectedComponentIn (Z i ⁻¹' ball x (2*ρ)) p⊆G.parameter '' ball 0 (D/8) := by
  intro Y Z N reg
  let T:=fun i v=>b i • coordinateToEuclidean (s.position v)
  let c:=fun i=>x+T i (q i)
  have expr(i:ℕ)(v:s.carrier): Z i v=T i v-T i (q i):=by dsimp only [Z,Y,T,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub]
  have d(i:ℕ)(v:s.carrier):dist (T i v) (c i)=dist (Z i v) x:=by
    rw [expr,dist_eq_norm,dist_eq_norm];congr 1;dsimp only [c];abel
  have cb(i:ℕ)(v:s.carrier):surfaceCurvatureScale (fun p=>b i • s.position p) v=surfaceCurvatureScale (Y i) v:=by
    have e:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 v
    simp only [sub_zero] at e
    rw [e,centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) v (bp i)]
  have rc:∃R>0,∃B:ℝ,∀ᶠ i in l,∀v:s.carrier,dist (T i v) (c i)<R → surfaceCurvatureScale (fun p=>b i • s.position p) v≤B:=by
    obtain ⟨R,rp,B,cap⟩:=reg
    exact ⟨R,rp,B,cap.mono fun i bd v inn=>cb i v ▸ bd v (d i v ▸ inn)⟩
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨B,D,_,dp,_,disks⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks s bp c rc N nc unit orth
  let ρ:=D/40
  have rp:0<ρ:=div_pos dp (by norm_num)
  refine ⟨B,D,ρ,dp,rp,?_⟩
  filter_upwards [disks] with i row p pn
  have near:dist (T i p) (c i)<ρ:=d i p ▸ pn
  obtain ⟨G⟩:=row p (near.trans_le (by dsimp only [ρ];linarith))
  have eq:T i ⁻¹' ball (c i) (2*ρ)=Z i ⁻¹' ball x (2*ρ):=by
    ext k;change dist (T i k) (c i)<_ ↔ dist (Z i k) x<_;rw [d]
  have trap:=raw_tangent_disk_traps_connected_component (bp i) G (unit p) rp (show 4*ρ<D by dsimp only [ρ];linarith) near
  change connectedComponentIn (T i ⁻¹' ball (c i) (2*ρ)) p⊆_ at trap
  rw [eq] at trap
  refine ⟨G,fun k hk=>?_⟩
  obtain ⟨z,iz,rfl⟩:=trap hk
  exact ⟨normalReferencePlaneCoordinates (unit p) z,(normalReferencePlaneCoordinates_ball (unit p)).mpr ((closedBall_subset_ball (show 4*ρ<D/8 by dsimp only [ρ];linarith)) iz),rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_near_original_seed_in_a_regular_centered_observation_window_has_its_entire_clipped_component_trapped_in_the_inner_eighth_of_its_own_uniform_tangent_graph
