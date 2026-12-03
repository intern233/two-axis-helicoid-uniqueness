import TwoAxisHelicoid.OrientedHarmonicNormal
import TwoAxisHelicoid.PaperAllTopologicalEndGlobalPrimitive
import TwoAxisHelicoid.PaperDiskFormsPeriodSystem
import TwoAxisHelicoid.PaperActualHarmonicCoordinateDisks
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section

theorem physical_real_part_preserves_complex_primitive {G:ℂ→ℂ} {H:ℂ→ℝ} {a z:ℂ}
    (hg:HasDerivAt G a z) (hh:HasFDerivAt H (realCoefficientDerivative a) z):
    HasDerivAt (fun w=>(H w:ℂ)+I*((G w).im:ℂ)) a z:=by
  let T:ℝ→L[ℝ]ℂ:=I • ofRealCLM
  let J:=ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a
  have im:=imCLM.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  have d:HasFDerivAt (fun w=>(H w:ℂ)+I*((G w).im:ℂ))
      ((ofRealCLM.comp (realCoefficientDerivative a))+T.comp (imCLM.comp (J.restrictScalars ℝ))) z:=
    (ofRealCLM.hasFDerivAt.comp z hh).add (T.hasFDerivAt.comp z im)
  have e:J.restrictScalars ℝ=(ofRealCLM.comp (realCoefficientDerivative a))+T.comp (imCLM.comp (J.restrictScalars ℝ)):=by
    ext w
    change w*a=((w*a).re:ℂ)+I*((w*a).im:ℂ)
    rw [mul_comm I,Complex.re_add_im]
  simpa only [J,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using!
    (hasFDerivAt_of_restrictScalars ℝ d (f':=J) e).hasDerivAt

/-- True single-valued holomorphic complexifications of the Cartesian
coordinate functions on the raw topological annular end. Their real
parts are exactly the actual physical coordinates, and their complex
derivatives are exactly the Weierstrass differentials, even at zeros. -/
theorem PaperSurface.raw_oriented_end_single_valued_complex_coordinates (s:PaperSurface):
    let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
    IsCompact K ∧ ∃ S:ChartedSpace ℂ s.carrier,letI:=S
      ∃ cm:IsManifold 𝓘(ℂ,ℂ) ω s.carrier,letI:=cm
        ∃ N:s.carrier→Fin 3→ℝ,Continuous N ∧ (∀ p,N p ⬝ᵥ N p=1) ∧
        (∀ e∈atlas ℂ s.carrier,∀ z∈e.target,N (e.symm z)=harmonicChartNormal (s.position ∘ e.symm) z) ∧
        (∀ e∈atlas ℂ s.carrier,HarmonicImmersionChart s.position e) ∧
        ∀ k:Fin 3,∃ W:s.carrier→ℂ,(∀ x,(W x).re=s.position x k) ∧ ∀ p:s.carrier,
          ∃ r:ℝ,0<r ∧ ball (chartAt ℂ p p) r⊆(chartAt ℂ p).target ∧
            ∀ z∈ball (chartAt ℂ p p) r,(chartAt ℂ p).symm z∉K→
              HasDerivAt (W ∘ (chartAt ℂ p).symm) (immersionComplexCoefficient (s.position ∘ (chartAt ℂ p).symm) z k) z:=by
  let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
  have compact:IsCompact K:=s.topologicalType.isProperMap.isCompact_preimage (puncturedGeneratorCore_isCompact _)
  obtain ⟨V,_,S,cm,oriented⟩:=punctured_torus_minimal_induced_oriented_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _ :=S
  let _ :=cm
  let _:LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ s.carrier
  have charts:∀ e∈atlas ℂ s.carrier,HarmonicImmersionChart s.position e:=fun e h=>(oriented e h).2
  obtain ⟨N,normal,unit,cont⟩:=oriented_harmonic_atlas_unit_normal oriented
  refine ⟨compact,S,cm,N,cont,unit,normal,charts,?_⟩
  intro k
  obtain ⟨A,compat,coeff⟩:=actual_harmonic_immersion_coordinate_disks s.position charts k
  let sys:=primitivePeriodSystemOfDisks A compat
  obtain ⟨F,loc⟩:=actual_punctured_torus_end_global_primitive s.topologicalType sys
  let W:=fun x=> (s.position x k:ℂ)+I*((F x).im:ℂ)
  refine ⟨W,fun x=>by simp [W],?_⟩
  intro p
  let e:=chartAt ℂ p
  refine ⟨A.radius p,A.radius_pos p,A.ball_target p,?_⟩
  intro z member outside
  have zt:=A.ball_target p member
  have ez:e (e.symm z)=z:=e.right_inv zt
  have inside:e.symm z∈A.primitives.domain p:=⟨e.map_target zt,by change e (e.symm z)∈ball _ _;rwa [ez]⟩
  let C:=F (e.symm z)-A.localIntegral p z
  have ge:(F ∘ e.symm)=ᶠ[𝓝 z] fun w=>A.localIntegral p w+C:=by
    filter_upwards [(e.symm.continuousAt zt).eventually (loc p (e.symm z) outside inside),e.open_target.mem_nhds zt] with w hw wt
    change F (e.symm w)-A.localIntegral p (e (e.symm w))=F (e.symm z)-A.localIntegral p (e (e.symm z)) at hw
    rw [e.right_inv wt,ez] at hw
    change F (e.symm w)=A.localIntegral p w+(F (e.symm z)-A.localIntegral p z)
    linear_combination hw
  have dg:=((A.localIntegral_hasDerivAt p member).add_const C).congr_of_eventuallyEq ge
  rw [coeff] at dg
  exact physical_real_part_preserves_complex_primitive dg
    (scalarComplexCoefficient_hasFDerivAt (((charts e (chart_mem_atlas ℂ p) z zt).1 k).1.differentiableAt (by norm_num)))

theorem PaperSurface.raw_end_single_valued_complex_coordinates (s:PaperSurface):
    let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
    IsCompact K ∧ ∃ S:ChartedSpace ℂ s.carrier,letI:=S
      ∃ cm:IsManifold 𝓘(ℂ,ℂ) ω s.carrier,letI:=cm
        (∀ e∈atlas ℂ s.carrier,HarmonicImmersionChart s.position e) ∧
        ∀ k:Fin 3,∃ W:s.carrier→ℂ,(∀ x,(W x).re=s.position x k) ∧ ∀ p:s.carrier,
          ∃ r:ℝ,0<r ∧ ball (chartAt ℂ p p) r⊆(chartAt ℂ p).target ∧
            ∀ z∈ball (chartAt ℂ p p) r,(chartAt ℂ p).symm z∉K→
              HasDerivAt (W ∘ (chartAt ℂ p).symm) (immersionComplexCoefficient (s.position ∘ (chartAt ℂ p).symm) z k) z:=by

  obtain ⟨compact,S,cm,_,_,_,_,charts,h⟩:=s.raw_oriented_end_single_valued_complex_coordinates
  exact ⟨compact,S,cm,charts,h⟩

end
end TwoAxisHelicoid.Paper
