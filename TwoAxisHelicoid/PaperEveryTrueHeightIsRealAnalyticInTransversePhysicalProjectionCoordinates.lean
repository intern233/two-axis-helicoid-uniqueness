import TwoAxisHelicoid.PaperTrueSemicircularSheetsWithFiniteInnerZerosAndOneSignEdgesHaveFinitelyManyInteriorDomains
import TwoAxisHelicoid.PaperActualNormalAnnihilatesAnalyticNullCoordinateVector
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex Manifold
open scoped Topology RealInnerProductSpace unitInterval ContDiff Manifold
/-- The actual harmonic immersion in its induced atlas gives a real
analytic height as a function of the actual transverse plane coordinates.
This constructs the germ at any original point, including endpoints of a
prescribed material arc. -/
theorem each_linear_physical_height_has_a_real_analytic_germ_in_transverse_projection_coordinates
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {m:E3}(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (h:E3→L[ℝ]ℝ)(p:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    inner ℝ m (N (X p))≠0 → ∃f:ℂ→ℝ,AnalyticAt ℝ f (P (X p)) ∧ ∀ᶠ q in 𝓝 p,h (X q)=f (P (X q)):=by
  intro X transv
  obtain ⟨S,manifold,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _ :ChartedSpace ℂ s.carrier:=S
  let e:=chartAt ℂ p
  let z:=e p
  have ep:p∈e.source:=mem_chart_source ℂ p
  have ez:e.symm z=p:=e.left_inv ep
  have data:=charts e (chart_mem_atlas ℂ p) z (e.map_source ep)
  let C:=s.position ∘ e.symm
  have analytic:AnalyticAt ℝ C z:=analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (data.1 j))
  let D:=coordinateToEuclidean.comp (fderiv ℝ C z)
  have dX:HasFDerivAt (X ∘ e.symm) D z:=coordinateToEuclidean.hasFDerivAt.comp z analytic.differentiableAt.hasFDerivAt
  have aX:AnalyticAt ℝ (X ∘ e.symm) z:=(coordinateToEuclidean.analyticAt _).comp analytic
  have dxinj:Injective D:=by
    let equiv:= (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 3=>ℝ)).symm
    exact equiv.injective.comp data.2.2
  have orth(v:ℂ):inner ℝ (D v) (N (X p))=0:=by
    have raw:=normal.perpendicular (X ∘ e.symm) z D dX (Eventually.of_forall (fun q=>mem_range_self (e.symm q))) v
    simpa only [comp_apply,ez] using raw
  let A:=P.comp D
  have aInj:Injective A:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have vanish:fixedNormalProjection m (D v)=0:=norm_eq_zero.mp (by rw [iso];change ‖A v‖=0;rw [hv,norm_zero])
    rw [fixedNormalProjection_apply,projectedTangentVelocity] at vanish
    have parallel:D v=inner ℝ (D v) m • m:=sub_eq_zero.mp vanish
    have zero:inner ℝ (D v) m=0:=by
      have hn:=orth v
      nth_rw 1 [parallel] at hn
      rw [real_inner_smul_left] at hn
      exact (mul_eq_zero.mp hn).resolve_right transv
    apply dxinj
    rw [map_zero,parallel,zero,zero_smul]
  let E:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective A.toLinearMap ⟨aInj,LinearMap.surjective_of_injective aInj⟩).toContinuousLinearEquiv
  let f:=P ∘ X ∘ e.symm
  have sm:ContDiffAt ℝ ω f z:=((P.analyticAt _).comp aX).contDiffAt
  have df:HasFDerivAt f (E:ℂ→L[ℝ]ℂ) z:=P.hasFDerivAt.comp z dX
  let d:=sm.toOpenPartialHomeomorph f df (by simp)
  have ds:z∈d.source:=sm.mem_toOpenPartialHomeomorph_source df (by simp)
  have center:d z=P (X p):=by change P (X (e.symm z))=P (X p);rw [ez]
  have back:d.symm (P (X p))=z:=center ▸ d.left_inv ds
  have inv:ContDiffAt ℝ ω d.symm (P (X p)):=center ▸ sm.to_localInverse df (by simp)
  let H:=h ∘ X ∘ e.symm
  have ah:AnalyticAt ℝ H z:=(h.analyticAt _).comp aX
  refine ⟨H ∘ d.symm,(back.symm ▸ ah).comp inv.analyticAt,?_⟩
  have near:∀ᶠ q in 𝓝 p,e q∈d.source:=e.continuousAt ep (d.open_source.mem_nhds ds)
  filter_upwards [near,e.open_source.mem_nhds ep] with q qs qe
  have proj:d (e q)=P (X q):=by change P (X (e.symm (e q)))=P (X q);rw [e.left_inv qe]
  change h (X q)=h (X (e.symm (d.symm (P (X q)))))
  rw [←proj,d.left_inv qs,e.left_inv qe]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_linear_physical_height_has_a_real_analytic_germ_in_transverse_projection_coordinates
