import TwoAxisHelicoid.PaperSparseMovingSlabsAndOneBoundedGaussLatitudeGiveAllWeierstrassPolesOnAProperlyRotatedUnmarkedSurface
import TwoAxisHelicoid.PaperUniformEndTransversalityMakesEveryRemoteSectionNormalToItsProjectionPlaneAConnectedSingleGraph
import Mathlib.Topology.Algebra.Module.Cardinality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- Connected sufficiently remote sections in an arbitrary real unit
direction force its measured directional height form to have the same
double pole in the original prescribed filled chart. -/
theorem connected_sufficiently_remote_sections_force_the_actual_directional_height_double_pole
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ (a:E3), ‖a‖=1 → ∀K:ℝ, (∀ c:ℝ, K < |c| → IsPreconnected {p:M | inner ℝ (p:E3) a=c}) →
    MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 ∧
      meromorphicOrderAt (paperChartDirectionalHeight N E.coord a) 0=((-2:ℤ):WithTop ℤ) := by
  let _:=S
  let _:=hS.1
  intro E he a unit K sections
  obtain ⟨R,_,align⟩ := paper_proper_rotation_with_prescribed_physical_height_axis a unit
  obtain ⟨rawP,N',T,normalP,hT,D,hd,phys⟩:=
    any_orthogonal_change_of_spatial_coordinates_carries_the_given_induced_puncture_with_its_actual_parametrization raw normal hS R E he
  let _:=T
  let _:=hT.1
  obtain ⟨B,count,t,force⟩:=one_connected_high_generic_plane_section_of_the_original_punctured_torus_forces_its_height_double_pole rawP normalP hT D hd
  obtain ⟨c,good,high⟩:=(count.dense_compl ℝ).exists_mem_open isOpen_Ioi (show (Ioi (max K t)).Nonempty from nonempty_Ioi)
  have ht : t < |c| := (le_max_right K t).trans_lt high |>.trans_le (le_abs_self _)
  have hk : K < |c| := (le_max_left K t).trans_lt high |>.trans_le (le_abs_self _)
  let f:M≃ₜ(R '' M):=R.toHomeomorph.image M
  have pos (p:M) : ((f p:E3) 2)=inner ℝ (p:E3) a := by
    change (R (p:E3)) 2=_
    rw [←align,←R.inner_map_map,R.apply_symm_apply,inner_e3]
  have eq : {p:R '' M | (p:E3) 2=c}=f '' {p:M | inner ℝ (p:E3) a=c} := by
    ext p
    constructor
    · intro h
      refine ⟨f.symm p,?_,f.apply_symm_apply _⟩
      change inner ℝ (f.symm p:E3) a=c
      rw [←pos,f.apply_symm_apply]
      exact h
    · rintro ⟨q,v,rfl⟩
      exact (pos q).trans v
  obtain ⟨mer,ord⟩:=force c ht good (eq ▸ (sections c hk).image _ f.continuous.continuousOn)
  let Y:=fun z=>WithLp.ofLp (R (E.coord.symm z:E3))
  let Z:=(fun q:R '' M=>WithLp.ofLp (q:E3)) ∘ D.coord.symm
  have YZ : Y=Z := funext fun z=>congrArg WithLp.ofLp (phys z).symm
  have merY:MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0:=YZ ▸ mer
  have ordY:meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ):=YZ ▸ ord
  have eq:=vertical_coefficient_of_the_rotated_inclusion_is_the_original_pulled_back_height raw normal hS E he R
  rw [align] at eq
  exact ⟨merY.congr eq,(meromorphicOrderAt_congr eq).symm.trans ordY⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_sufficiently_remote_sections_force_the_actual_directional_height_double_pole
