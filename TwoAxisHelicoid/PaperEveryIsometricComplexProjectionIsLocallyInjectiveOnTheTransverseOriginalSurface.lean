import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Every isometric choice of complex coordinates on the same physical
projection plane is locally injective on the original transverse surface. -/
theorem isometric_complex_horizontal_coordinates_separate_original_points_near_each_transverse_point
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(piso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (p:s.carrier)(reg:inner ℝ m (N p)≠0):
    ∃U∈𝓝 p,InjOn (P ∘ coordinateToEuclidean ∘ s.position) U:=by
  let X:=coordinateToEuclidean ∘ s.position
  let Q:=concentrationPlaneProjection mu
  obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth mu
  obtain ⟨e,src,eq⟩:=loc p reg
  refine ⟨e.source,e.open_source.mem_nhds src,?_⟩
  intro a ha b hb same
  change P (X a)=P (X b) at same
  have vanish:fixedNormalProjection m (X a-X b)=0:=norm_eq_zero.mp (by rw [piso,map_sub,same,sub_self,norm_zero])
  have collapse(v:E3):Q (fixedNormalProjection m v)=Q v:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,show Q m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,sub_zero]
  apply e.injOn ha hb
  rw [←eq]
  change Q (X a)=Q (X b)
  apply sub_eq_zero.mp
  rw [←map_sub,←collapse,vanish,map_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isometric_complex_horizontal_coordinates_separate_original_points_near_each_transverse_point
