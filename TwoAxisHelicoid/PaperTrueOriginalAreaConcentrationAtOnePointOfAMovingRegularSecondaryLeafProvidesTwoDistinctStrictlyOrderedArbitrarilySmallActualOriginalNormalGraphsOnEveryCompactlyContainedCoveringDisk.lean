import TwoAxisHelicoid.PaperEveryPrescribedLowNormalFiberSeedOfAnArbitrarilyRecenteredOriginalSurfaceExtendsExactlyOverEveryCompactSubsetOfOneUniformGenuineRegularSecondaryLeafParameterWindow
import TwoAxisHelicoid.PaperOnEveryCompactPartOfASmoothImmersedSecondaryMaterialTrackAllApproachingOriginalTangentPlanesConvergeUniformlyToTheirCorrespondingParameterPlanes
import TwoAxisHelicoid.PaperAtEveryAreaConcentrationMarkOfAnImmersedRegularSecondaryLeafParameterInfinitelyManyDistinctOriginalSheetsMeetItsOwnExactNormalFiber
import TwoAxisHelicoid.PaperControlledPhysicalDiskGraphs
import TwoAxisHelicoid.PaperPlaqueNormalAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
/-- Area concentration at the disk center gives two ordered original normal
graphs on the entire compactly contained disk. The immersion may repeat
spatial values; continuation takes place over the parameter disk. -/
theorem RegularCenteredMaterialTrack.area_concentration_at_its_center_produces_two_ordered_actual_original_normal_graphs_on_every_compactly_contained_disk
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(op:IsOpen Ω)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,ContDiffAt ℝ ∞ F z ∧ Injective (fderiv ℝ F z)):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let V:=euclideanUnitChartNormal F
    X 0∈areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (l:Filter ℕ) →
    ∀r>0,closedBall (0:ℂ) r⊆Ω → ∀ε>0,∀ᶠ i in (l:Filter ℕ),∃u v:ℂ→ℝ,∃f g:ℂ→s.carrier,
      ContinuousOn u (ball 0 r) ∧ ContinuousOn v (ball 0 r) ∧ ContinuousOn f (ball 0 r) ∧ ContinuousOn g (ball 0 r) ∧
      ∀w∈ball (0:ℂ) r,u w<v w ∧ |u w|<ε ∧ |v w|<ε ∧ Z i (f w)=X w+u w • V w ∧ Z i (g w)=X w+v w • V w := by
  intro Z X V conc r rp sub
  let N:=ν ∘ coordinateToEuclidean ∘ s.position
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have sx(w:ℂ)(hw:w∈Ω):ContDiffAt ℝ ∞ X w:=coordinateToEuclidean.contDiff.contDiffAt.comp w (geom w hw).1
  have sv(w:ℂ)(hw:w∈Ω):ContDiffAt ℝ ∞ V w:=smooth_actual_chart_unit_normal (geom w hw).1 (geom w hw).2
  have z0:(0:ℂ)∈Ω:=sub (mem_closedBall_self rp.le)
  apply two_original_normal_graphs_over_compact_disk Z N nc (fun i=>surfaceCartesianEquiv.symm.injective.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).injective) (fun i p=>centered_original_dilation_has_a_genuine_smooth_immersed_chart_with_the_original_material_normal orth (q i) p (bp i)) op X V
    (fun w hw=>(sx w hw).contDiffWithinAt) (fun w hw=>(sv w hw).contDiffWithinAt) rp sub
  · intro ε ep
    filter_upwards [track.true_area_concentration_gives_unbounded_material_multiplicity_on_the_exact_normal_of_the_immersed_parameter finer bp normal z0 (geom 0 z0).1 (geom 0 z0).2 conc ε ep 2] with i ⟨S,card,hit⟩
    obtain ⟨t,it,h,ih,neq⟩:=Finset.one_lt_card.mp (show 1<S.card by omega)
    obtain ⟨st,p,pt⟩:=hit t it
    obtain ⟨sh,m,mh⟩:=hit h ih
    rcases lt_or_gt_of_ne neq with lt|gt
    · exact ⟨p,m,t,h,lt,st,sh,pt,mh⟩
    · exact ⟨m,p,h,t,gt,sh,st,mh,pt⟩
  · exact track.every_low_original_seed_extends_to_an_exact_normal_section_over_each_compact_subset_of_one_uniform_local_parameter_window finer bp normal op geom
  · intro z iz
    obtain ⟨d,dp,angles⟩:=track.original_normals_near_a_smooth_parameter_approach_its_own_unoriented_normal finer bp normal iz (geom z iz).1 (geom z iz).2 (1/16) (by norm_num)
    have near:∀ᶠ w in 𝓝 z,dist (X w) (X z)<d/2:=(sx z iz).continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos dp))
    have vary:∀ᶠ w in 𝓝 z,dist (V w) (V z)<1/16:=(sv z iz).continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/16))
    refine ⟨_,inter_mem (op.mem_nhds iz) (near.and vary),d/2,half_pos dp,?_⟩
    filter_upwards [angles] with i angle w hw p t thin eq
    have wi:w∈Ω ∧ dist (X w) (X z)<d/2 ∧ dist (V w) (V z)<1/16:=hw
    have dist':dist (Z i p) (X w)=|t|:=by rw [eq,dist_eq_norm,show X w+t • V w-X w=t • V w by abel,norm_smul,Real.norm_eq_abs,euclideanUnitChartNormal_unit (geom w wi.1).2,mul_one]
    have bound:=angle p ((dist_triangle (Z i p) (X w) (X z)).trans_lt (by rw [dist'];linarith [wi.2.1]))
    exact (plaque_directed_normal_bounds (unit p) bound (show ‖V w-V z‖<1/16 from dist_eq_norm (V w) (V z) ▸ wi.2.2)).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.area_concentration_at_its_center_produces_two_ordered_actual_original_normal_graphs_on_every_compactly_contained_disk
