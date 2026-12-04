import TwoAxisHelicoid.PaperFiniteHeightEquatorialSubsequence
import TwoAxisHelicoid.PaperFlatMaterialDisksControlAllCurvature
import TwoAxisHelicoid.PaperFlatDisksGiveFixedSecondaryNormalFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- At a finite-height escaping primary marking, the selected secondary equatorial
point has bounded true curvature on a fixed neighborhood and unbounded actual-normal
multiplicity on a relative disk in the equator. -/
theorem secondary_flat_disk_events_give_regular_equatorial_marks
    (s:PaperSurface) {n:E3} (unit:‖n‖=1) {Z:ℕ→E3} {c:ℝ}
    (high:Tendsto (fun i=>‖Z i‖) atTop atTop) (positive:∀i,0<‖Z i‖) (level:∀i,inner ℝ (Z i) n=c)
    {β:ℕ→ℝ} (bp:∀i,0<β i) (small:Tendsto β atTop (𝓝 0)) {q:ℕ→s.carrier}
    (close:Tendsto (fun i=>dist (β i • coordinateToEuclidean (s.position (q i))) (‖Z i‖⁻¹ • Z i)) atTop (𝓝 0))
    (row:∀i,‖Z i‖/2<‖centralHeightPlaneBase n (Z i)‖→0<‖Z i‖→
      Nonempty (PhysicalPlanarDiskFamily (fun t=>β i • coordinateToEuclidean (s.position t))
        (‖Z i‖⁻¹ • centralHeightPlaneBase n (Z i)) unit (1/4) ‖Z i‖⁻¹ (i+2))):
    ∃e:E3,‖e‖=1 ∧ inner ℝ e n=0 ∧ ∃φ:ℕ→ℕ,StrictMono φ ∧
      Tendsto (fun i=>β (φ i) • coordinateToEuclidean (s.position (q (φ i)))) atTop (𝓝 e) ∧
      (∃δ>0,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,dist (β (φ i) • coordinateToEuclidean (s.position p)) e<δ→
        surfaceCurvatureScale (fun t=>β (φ i) • s.position t) p≤B) ∧
      ∀w:E3,inner ℝ w n=0→dist w e<1/4→∀ε>0,∀k:ℕ,∀ᶠ i in atTop,
        ∃T:Finset ℝ,T.card=k ∧ ∀t∈T,|t|<ε ∧ w+t • n∈range (fun p=>β (φ i) • coordinateToEuclidean (s.position p)):=by
  obtain ⟨good,e,un,orth,φ,inc,limit,center⟩:=finite_height_has_equatorial_subsequence unit high positive level
  let d:=fun i=>‖Z (φ i)‖⁻¹ • centralHeightPlaneBase n (Z (φ i))
  have width:Tendsto (fun i=>‖Z (φ i)‖⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (high.comp inc.tendsto_atTop)
  have fam:∀ᶠ i in atTop,Nonempty (PhysicalPlanarDiskFamily (fun t=>β (φ i) • coordinateToEuclidean (s.position t))
        (d i) unit (1/4) ‖Z (φ i)‖⁻¹ (φ i+2)):=by
    filter_upwards [inc.tendsto_atTop.eventually good] with i g
    exact row _ g (positive _)
  have center':Tendsto d atTop (𝓝 e):=center
  refine ⟨e,un,orth,φ,inc,?_,raw_flat_material_disks_control_all_nearby_curvature s (fun i=>bp (φ i))
    (small.comp inc.tendsto_atTop) (by intro h;rw [h,norm_zero] at un;norm_num at un) center' width (by norm_num) fam,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have d0:=tendsto_iff_dist_tendsto_zero.mp limit
    have add:=(close.comp inc.tendsto_atTop).add d0
    rw [add_zero] at add
    exact squeeze_zero (fun _=>dist_nonneg) (fun i=>dist_triangle _ (‖Z (φ i)‖⁻¹ • Z (φ i)) e) add
  · intro w wh wd ε ep k
    have md:= (tendsto_const_nhds (x:=w)).dist center'
    filter_upwards [fam,width.eventually (gt_mem_nhds ep),md.eventually (gt_mem_nhds wd),inc.tendsto_atTop.eventually_ge_atTop k] with i ⟨F⟩ tight near large
    have same:inner ℝ w n=inner ℝ (d i) n:=by simp only [wh,d,real_inner_smul_left,centralHeightPlaneBase_zero_height unit,mul_zero]
    have inj:Injective (fun t=>β (φ i) • coordinateToEuclidean (s.position t)):=fun p r h=>
      s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective ((smul_right_injective E3 (bp _).ne') h))
    obtain ⟨T,card,hits⟩:=F.fixed_normal_fiber_hits inj same near k (by omega)
    exact ⟨T,card,fun t ht=>⟨((hits t ht).1).trans tight,(hits t ht).2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.secondary_flat_disk_events_give_regular_equatorial_marks
