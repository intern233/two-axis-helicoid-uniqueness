import TwoAxisHelicoid.PaperTheCompatibleNormalizedDisksOfOneGenuineTranslatedOriginalSequenceDefineConnectedRegularSecondaryLeavesContainingEveryConnectedActualPlaque
import TwoAxisHelicoid.PaperTheLocalOriginalCurvatureRegularityOfEveryPointOfAMaterialCenteredSecondaryZoomIsEquivalentToItsExclusionFromTheTrueSecondaryConcentrationSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
def secondaryMaterialTrace (s:PaperSurface)(centers:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ):Set E3:=
  materialSetTrace l (fun i=>range (coordinateToEuclidean ∘ centeredCurvatureDilation s.position (centers i) (b i)))
def secondaryMaterialSingularSet (s:PaperSurface)(centers:ℕ→s.carrier)(a t:ℕ→ℝ)(l:Ultrafilter ℕ):Set E3:=
  ActualSecondaryCurvatureConcentrations s a t (fun i=>a i • coordinateToEuclidean (s.position (centers i))) (l:Filter ℕ)
theorem CenteredOriginalLimitDisk.position_mem_secondaryMaterialTrace
    {s:PaperSurface}{centers:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s centers b l)
    (z:ℂ)(hz:z∈ball (0:ℂ) Q.radius):coordinateToEuclidean (Q.position z)∈secondaryMaterialTrace s centers b l:=by
  have lim:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at hz)
  exact materialSetTrace_contains_marked_limit (Eventually.of_forall fun i=>mem_range_self (Q.parameter i z)) lim

def trueSecondaryLeafAtlas (s:PaperSurface)(centers:ℕ→s.carrier)(a t:ℕ→ℝ)(l:Ultrafilter ℕ)
    (finer:(l:Filter ℕ)≤atTop)(ap:∀i,0<a i)(tp:∀i,0<t i):
    SecondaryBlowdownAtlas s centers (fun i=>a i/t i) l (secondaryMaterialSingularSet s centers a t l)
      (secondaryMaterialTrace s centers (fun i=>a i/t i) l):=by
  let b:=fun i=>a i/t i
  have bp(i):0<b i:=div_pos (ap i) (tp i)
  refine ⟨bp,the_actual_secondary_curvature_concentration_set_is_closed _ _ _ _ _,materialSetTrace_closed _ _,?_⟩
  intro x xr
  have window:=(a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set s centers ap tp l x).mpr xr.2
  have disk:=every_curvature_regular_spatial_point_in_the_true_material_trace_of_arbitrary_original_translations_and_dilations_is_the_center_of_a_genuine_analytic_limit_disk s centers finer bp x xr.1 window
  exact SecondaryRegularPatch.ofCenteredDisk disk.choose disk.choose_spec disk.choose.position_mem_secondaryMaterialTrace
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.trueSecondaryLeafAtlas
