import TwoAxisHelicoid.PaperIntrinsicSecondaryLeavesOfActualTranslatedOriginalDisksArePathConnectedHausdorffSmoothSurfacesWithGenuineRegularHarmonicConformalCharts
import TwoAxisHelicoid.PaperTheTangentNormalAndAllNearbyActualMaterialNormalsOfAnySmoothImmersedSecondaryLeafParameterAreDeterminedByItsGenuineCenteredDiskGerms
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold
theorem SecondaryBlowdownAtlas.continuous_leaf_parameter_follows_actual_centered_material
    {s:PaperSurface}{centers:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:SecondaryBlowdownAtlas s centers b l S L){x:E3}(reg:x∈L\S)
    (win:∀z∉S,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers i) (b i) p)) z<R →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (centers i) (b i)) p≤B):
    letI:=A.intrinsicLeafTopology reg
    ∀F:ℂ→IntrinsicSecondaryLeaf A x,∀Ω:Set ℂ,(∀z∈Ω,ContinuousAt F z) →
      RegularCenteredMaterialTrack centers b l (fun z=>(F z).position) Ω:=by
  let _:=A.intrinsicLeafTopology reg
  intro F Ω cp
  refine ⟨?_,fun z _=>win (F z).position (A.leaf_subset_regular reg (F z).mem_leaf).2⟩
  intro z hz
  let q:=F z
  let Q:=A.patches q.position (A.leaf_subset_regular reg q.mem_leaf)
  obtain ⟨e,r,rp,_,src,ctr,tgt,val⟩:=A.intrinsicLeaf_chart_at reg q
  let φ:=fun w=>Q.reparam (e (F w))
  have atz:φ z=0:=by change Q.reparam (e q)=0;rw [ctr,map_zero]
  have lim:Tendsto φ (𝓝 z) (𝓝 (0:ℂ)):=atz ▸ (Q.reparam.continuous.continuousAt.comp ((e.continuousAt src).comp (cp z hz)))
  have eq:(fun w=>(F w).position) =ᶠ[𝓝 z] (coordinateToEuclidean ∘ Q.disk.position) ∘ φ:=by
    filter_upwards [(cp z hz) (e.open_source.mem_nhds src)] with w hw
    have eb:e (F w)∈ball (0:ℂ) r:=tgt ▸ e.map_source hw
    have id:=val _ eb
    rw [e.left_inv hw] at id
    exact id
  refine ⟨Q.disk,0,mem_ball_self Q.disk.positive,Q.atCenter,?_⟩
  rw [Filter.map_congr eq,←Filter.map_map]
  exact Filter.map_mono lim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.continuous_leaf_parameter_follows_actual_centered_material
