import TwoAxisHelicoid.PaperSeparateFlatDiskMaterialMarks
import TwoAxisHelicoid.PaperInfiniteFiberForcesAreaConcentration
import TwoAxisHelicoid.PaperFlatMaterialDisksControlAllCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- Geometrically disjoint, more and more numerous flattened graphs force true
rescaled induced area to diverge in every neighborhood, without a supplied normal or atlas. -/
theorem growing_flat_material_disks_force_physical_area_concentration
    (s:PaperSurface) {a:ℕ→ℝ} (pos:∀i,0<a i) (shrinks:Tendsto a atTop (𝓝 0))
    {x n:E3} (xn:x≠0) {unit:‖n‖=1} {c:ℕ→E3} (center:Tendsto c atTop (𝓝 x))
    {ε:ℕ→ℝ} (width:Tendsto ε atTop (𝓝 0)) {r:ℝ} (rp:0<r) {k:ℕ→ℕ} (many:Tendsto k atTop atTop)
    (fam:∀ᶠ j in atTop,Nonempty (PhysicalPlanarDiskFamily (fun q=>a j • coordinateToEuclidean (s.position q))
      (c j) unit r (ε j) (k j+2))):x∈areaConcentrationSet (s.rescaledPhysicalArea a) atTop:=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _ :T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨δ,dp,C,curv⟩:=raw_flat_material_disks_control_all_nearby_curvature s pos shrinks xn center width rp fam
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,uN,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨B,D,_,Dp,_,disks⟩:=local_curvature_gives_uniform_tangent_disks s pos
    (x:=x) ⟨ball x δ,ball_mem_nhds x dp,C,curv⟩ _ nc uN orth
  have dr:=center.dist (tendsto_const_nhds (x:=x))
  simp only [dist_self] at dr
  have diam:Tendsto (fun i=>ε i+dist (c i) x) atTop (𝓝 0):=by simpa only [add_zero] using width.add dr
  intro U hU
  obtain ⟨u,up,sub⟩:=Metric.mem_nhds_iff.mp hU
  let ρ:=min (u/4) (min (r/4) (D/10))
  have ep:0<ρ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ur:ρ≤u/4:=min_le_left _ _
  have rr:ρ≤r/4:=(min_le_right _ _).trans (min_le_left _ _)
  have dd:ρ≤D/10:=(min_le_right _ _).trans (min_le_right _ _)
  let b:=tangentDiskAreaLower ρ
  have live:0<b:=tangentDiskAreaLower_pos ep
  have grow:Tendsto (fun k:ℕ=>(k:ℝ≥0∞)*b) atTop (𝓝 ⊤):=by
    simpa only [ENNReal.top_mul live.ne'] using (ENNReal.Tendsto.mul_const (b:=b) ENNReal.tendsto_nat_nhds_top (Or.inl (by simp)))
  apply ENNReal.tendsto_nhds_top
  intro m
  obtain ⟨k₀,large⟩:=(grow.eventually (Ioi_mem_nhds (by simp:(m:ℝ≥0∞)<⊤))).exists
  filter_upwards [fam,disks,diam.eventually (gt_mem_nhds ep),dr.eventually (gt_mem_nhds (show 0<r/4 by positivity)),many.eventually_ge_atTop k₀] with j ⟨F⟩ gs near close size
  let Z:=fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)
  let V:=Z ⁻¹' ball x (2*ρ)
  have op:IsOpen V:=isOpen_ball.preimage ((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a j))
  obtain ⟨loc,sep⟩:=F.separate_components_at_center rp near (show ρ≤2*ρ by linarith) (show 2*ρ+dist (c j) x<r by linarith)
  let p:=fun i:Fin (k j+2)=>F.mark i 0
  have lower(i:Fin (k j+2)):b≤(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea (connectedComponentIn V (p i)):=by
    obtain ⟨G⟩:=gs (p i) ((loc i).trans_le (by linarith))
    exact physical_component_contains_uniform_positive_area (pos j) G (uN _) Dp ep (by linarith) (loc i)
  have all:=finite_separate_components_force_area s.physicalRiemannianArea ((ENNReal.ofReal (a j))^2) b V op p
    (fun i=>show dist (Z (p i)) x<2*ρ from (loc i).trans (by linarith)) sep lower
  rw [Fintype.card_fin] at all
  have count:(k₀:ℝ≥0∞)≤(k j+2:ℕ):=by exact_mod_cast (show k₀≤k j+2 by omega)
  apply large.trans_le ((mul_le_mul_of_nonneg_right count bot_le).trans (all.trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le)))
  exact preimage_mono ((ball_subset_ball (by linarith:2*ρ≤u)).trans sub)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.growing_flat_material_disks_force_physical_area_concentration
