import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology RealInnerProductSpace
/-- A connected lift in the good locus uniquely determines any other continuous
lift from the same marked point, even if the other lift has no regularity bound. -/
theorem one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space
    {A M B:Type*}[TopologicalSpace A][PreconnectedSpace A][TopologicalSpace M][T2Space M][TopologicalSpace B]
    (P:M→B){U:Set M}(loc:IsLocalHomeomorphOn P U)(a b:C(A,M))
    (reg:∀t,a t∈U)(projEq:∀t,P (a t)=P (b t))(o:A)(atO:a o=b o):∀t,a t=b t:=by
  let S:Set A:={t|a t=b t}
  have closed:IsClosed S:=isClosed_eq a.continuous b.continuous
  have opened:IsOpen S:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨e,src,same⟩:=loc _ (reg z)
    have bz:b z∈e.source:=(show a z=b z from hz) ▸ src
    filter_upwards [a.continuous.continuousAt (e.open_source.mem_nhds src),
      b.continuous.continuousAt (e.open_source.mem_nhds bz)] with t ha hb
    exact e.injOn ha hb (by rw [←same]; exact projEq t)
  have all:S=univ:=IsClopen.eq_univ ⟨closed,opened⟩ ⟨o,atO⟩
  intro t
  exact show t∈S from all.symm ▸ mem_univ t

/-- Uniqueness of a connected material lift for the actual Euclidean
orthogonal projection. Regularity is needed only along the first lift. -/
theorem a_transverse_material_lift_of_the_physical_projection_is_unique
    {A:Type*}[TopologicalSpace A][PreconnectedSpace A](s:PaperSurface)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(a b:C(A,s.carrier))(reg:∀t,inner ℝ m (N (a t))≠0)
    (projEq:∀t,fixedNormalProjection m (coordinateToEuclidean (s.position (a t)))=
      fixedNormalProjection m (coordinateToEuclidean (s.position (b t))))(o:A)(atO:a o=b o):
    ∀t,a t=b t:=by
  let X:=coordinateToEuclidean ∘ s.position
  let P:=concentrationPlaneProjection mu
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth mu
  have collapse(v:E3):P (fixedNormalProjection m v)=P v:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,sub_zero]
  apply one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (P ∘ X) loc a b reg _ o atO
  intro t
  exact (collapse _).symm.trans ((congrArg P (projEq t)).trans (collapse _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space
#print axioms TwoAxisHelicoid.Paper.a_transverse_material_lift_of_the_physical_projection_is_unique
