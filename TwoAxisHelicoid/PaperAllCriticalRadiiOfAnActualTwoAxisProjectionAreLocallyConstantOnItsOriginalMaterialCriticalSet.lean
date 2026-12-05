import TwoAxisHelicoid.PaperStrictlySubharmonicAnalyticProjectionRadiusHasOnlyOneLocalCriticalValueOnAnyTrueMinimalPatch
import TwoAxisHelicoid.PaperEveryExteriorOfTheActualProperTwoAxisProjectionIsConnectedEvenAtCriticalCylinders
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric InnerProductSpace Laplacian
open scoped Topology ContDiff Manifold
/-- The squared physical radius in the plane of the two specified axes. -/
def physicalTwoAxisRadiusSq (s:PaperSurface)(p:s.carrier):ℝ:=
  s.position p 0*s.position p 0+s.position p 2*s.position p 2

/-- The real part of an actual surface chart straightens a prescribed real
function at the marked point. -/
def HasPlanarRealCoordinateAt {T:Type*}[TopologicalSpace T](h:T→ℝ)(x:T):Prop:=
  ∃e:OpenPartialHomeomorph T ℂ,x∈e.source ∧ ∀q∈e.source,(e q).re=h q

/-- Projection onto a two-plane of an immersed real two-plane in three
dimensions has nonzero rank. -/
theorem the_first_and_last_rows_of_an_immersed_planar_differential_cannot_both_vanish
    {X:ℂ→Fin 3→ℝ}{p:ℂ}(differ:DifferentiableAt ℝ X p)(imm:Injective (fderiv ℝ X p)):
    fderiv ℝ (fun z=>X z 0) p≠0 ∨ fderiv ℝ (fun z=>X z 2) p≠0:=by
  by_contra! zero
  let L:=fderiv ℝ X p
  have row(j:Fin 3)(v:ℂ):(L v) j=fderiv ℝ (fun z=>X z j) p v:=by rw [fderiv_apply differ];rfl
  let T:ℂ→L[ℝ]ℝ := (ContinuousLinearMap.proj 1).comp L
  have inj:Injective T:=by
    intro u v eq
    apply imm
    funext j;fin_cases j
    · change L u 0=L v 0;rw [row,row,zero.1];rfl
    · exact eq
    · change L u 2=L v 2;rw [row,row,zero.2];rfl
  have dim:=LinearMap.finrank_le_finrank_of_injective (f:=T.toLinearMap) inj
  norm_num [Complex.finrank_real_complex] at dim

/-- Near every actual material point any nearby failure of a genuine
radius-square coordinate occurs at exactly the center's radius square. -/
theorem the_actual_two_axis_radius_square_has_locally_one_value_on_its_nonregular_material_locus
    (s:PaperSurface)(p:s.carrier):
    ∀ᶠ q in 𝓝 p,¬HasPlanarRealCoordinateAt (physicalTwoAxisRadiusSq s) q →
      physicalTwoAxisRadiusSq s q=physicalTwoAxisRadiusSq s p:=by
  obtain ⟨S,_,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _:=S
  let e:=chartAt ℂ p
  have ep:p∈e.source:=mem_chart_source ℂ _
  let z:=e p
  have ze:z∈e.target:=e.map_source ep
  let X:=s.position ∘ e.symm
  let f:=fun w:ℂ=>X w 0
  let g:=fun w:ℂ=>X w 2
  let h:=fun w:ℂ=>f w*f w+g w*g w
  have geom(w:ℂ)(we:w∈e.target):=(charts e (chart_mem_atlas ℂ p) w we)
  have analytic(w:ℂ)(we:w∈e.target):AnalyticAt ℝ h w:=by
    have af:=_root_.HarmonicAt.analyticAt ((geom w we).1 0)
    have ag:=_root_.HarmonicAt.analyticAt ((geom w we).1 2)
    exact (af.mul af).add (ag.mul ag)
  have back(q:s.carrier)(qe:q∈e.source):h (e q)=physicalTwoAxisRadiusSq s q:=by
    change physicalTwoAxisRadiusSq s (e.symm (e q))=_
    rw [e.left_inv qe]
  have produces(q:s.carrier)(qe:q∈e.source)(nz:fderiv ℝ h (e q)≠0):
      HasPlanarRealCoordinateAt (physicalTwoAxisRadiusSq s) q:=by
    obtain ⟨k,ks,kr,_⟩:=a_nonzero_real_analytic_scalar_differential_gives_a_true_planar_analytic_coordinate
      (analytic _ (e.map_source qe)) nz
    refine ⟨e.trans k,⟨qe,ks⟩,?_⟩
    intro u hu;exact (kr (e u)).trans (back u hu.1)
  by_cases zero:fderiv ℝ h z=0
  · have data:=geom z ze
    have rank:=the_first_and_last_rows_of_an_immersed_planar_differential_cannot_both_vanish
      ((spatial_harmonic_of_coordinates data.1).1.differentiableAt two_ne_zero) data.2.2
    have pos:=the_square_radius_of_a_nonconstant_rank_harmonic_projection_has_strictly_positive_laplacian
      (data.1 0) (data.1 2) rank
    have flat:=a_nonzero_laplacian_traps_the_critical_points_of_a_real_analytic_plane_function_at_one_value
      (analytic z ze) zero pos.ne'
    filter_upwards [e.open_source.mem_nhds ep,(e.continuousAt ep).eventually flat] with q qe cond bad
    rw [←back q qe,←back p ep]
    exact cond (not_ne_iff.mp (fun nz=>bad (produces q qe nz)))
  · have near:=((analytic z ze).fderiv.continuousAt).eventually_ne zero
    filter_upwards [e.open_source.mem_nhds ep,(e.continuousAt ep).eventually near] with q qe nz bad
    exact (bad (produces q qe nz)).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_first_and_last_rows_of_an_immersed_planar_differential_cannot_both_vanish
#print axioms TwoAxisHelicoid.Paper.the_actual_two_axis_radius_square_has_locally_one_value_on_its_nonregular_material_locus
