import TwoAxisHelicoid.PaperTheActualAnalyticHeightAndPhysicalSteepestSlopeOfEveryContinuousCartesianSectionOfTheOriginalDilatedSurfaceRecoverItsTrueFramedNormalAndSatisfyTheClassicalMinimalGraphEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace ContDiff

/-- Any extension of the measured original height minus a constant has
the genuine Cartesian minimal graph equation and geometric normal on
the projected domain. There is no regularity hypothesis on the extension. -/
theorem the_original_material_height_minus_any_real_floor_of_a_transversely_openly_projected_sheet_has_analytic_cartesian_minimal_equation_and_exact_measured_normal_on_its_true_domain
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (C:Set s.carrier)(u:ℂ→ℝ)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let f:=fun q:C=>P (X q.val)
    IsOpenEmbedding f→ (∀q:C,inner ℝ (N (X q.val)) m≠0)→
    (∀q:C,u (f q)=inner ℝ (X q.val) m-c)→
    ∀q:C,AnalyticAt ℝ u (f q) ∧ MinimalGraphEquation u (f q) ∧
      P (N (X q.val))= -(inner ℝ (N (X q.val)) m) • utsMgGrad u (f q):=by
  classical
  intro X P f emb tr trace q
  let D:=range f
  have od:IsOpen D:=emb.isOpen_range
  let e:C≃ₜD:=emb.isEmbedding.toHomeomorph
  let g:=fun y:ℂ=>if hy:y∈D then (e.symm ⟨y,hy⟩).val else q.val
  have inv(y:ℂ)(hy:y∈D):P (X (g y))=y:=by
    change P (X (if hy:y∈D then _ else q.val))=_
    rw [dite_eq_left hy];exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  have cg:ContinuousOn g D:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq:D.domRestrict g= (fun y:D=>(e.symm y).val):=by funext y;exact dite_eq_left y.property
    rw [eq];exact continuous_subtype_val.comp e.symm.continuous
  have belongs(y:ℂ)(hy:y∈D):g y∈C:=by dsimp only [g];rw [dite_eq_left hy];exact (e.symm ⟨y,hy⟩).property
  let h:=fun y:ℂ=>inner ℝ (X (g y)) m
  have realTrace(y:ℂ)(hy:y∈D):u y=h y-c:=by
    let v:C:=⟨g y,belongs y hy⟩
    have val:=trace v
    change u (P (X (g y)))=h y-c at val
    rwa [inv _ hy] at val
  let z:=f q
  have inside:z∈D:=mem_range_self q
  have actual:=an_actual_continuous_cartesian_section_of_the_original_surface_has_analytic_minimal_height_and_recovers_the_projected_normal_from_its_slope s normal zero_lt_one mu od cg
    (fun y hy=>by rw [one_smul];exact inv y hy)
    (fun y hy=>tr ⟨g y,belongs y hy⟩) z inside
  simp only [one_smul] at actual
  change AnalyticAt ℝ h z ∧ MinimalGraphEquation h z ∧
    P (N (X (g z)))= -(inner ℝ (N (X (g z))) m) • utsMgGrad h z at actual
  have same:g z=q.val:=by
    apply congrArg Subtype.val (a₁:= (⟨g z,belongs z inside⟩:C)) (a₂:=q)
    exact emb.injective (inv _ inside)
  have agree:u=ᶠ[𝓝 z] fun y=>h y-c:=by filter_upwards [od.mem_nhds inside] with y hy;exact realTrace y hy
  have slopes(v:ℂ):graphSlope u v=ᶠ[𝓝 z] graphSlope h v:=by
    filter_upwards [agree.eventually_nhds] with t eq
    change u=ᶠ[𝓝 t] fun y=>h y-c at eq
    change fderiv ℝ u t v=fderiv ℝ h t v
    rw [eq.fderiv_eq,fderiv_sub_const]
  have grad:utsMgGrad u z=utsMgGrad h z:=Complex.ext ((slopes 1).self_of_nhds) ((slopes I).self_of_nhds)
  refine ⟨(actual.1.sub analyticAt_const).congr agree.symm,?_,?_⟩
  · change (1+(graphSlope u I z)^2)*fderiv ℝ (graphSlope u 1) z 1-2*graphSlope u 1 z*graphSlope u I z*fderiv ℝ (graphSlope u I) z 1+(1+(graphSlope u 1 z)^2)*fderiv ℝ (graphSlope u I) z I=0
    rw [(slopes 1).self_of_nhds,(slopes I).self_of_nhds,(slopes 1).fderiv_eq,(slopes I).fderiv_eq]
    exact actual.2.1
  · change P (N (X q.val))= -(inner ℝ (N (X q.val)) m) • utsMgGrad u z
    rw [grad,←same];exact actual.2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_material_height_minus_any_real_floor_of_a_transversely_openly_projected_sheet_has_analytic_cartesian_minimal_equation_and_exact_measured_normal_on_its_true_domain
