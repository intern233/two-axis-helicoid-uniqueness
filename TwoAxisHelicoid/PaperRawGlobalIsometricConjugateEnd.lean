import TwoAxisHelicoid.PaperOriginalRawEndComplexCoordinates
import TwoAxisHelicoid.NullEuclideanMetric
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section

/-- A single globally defined conjugate immersion on the true original
end, with the complete differential of the conjugate map and equality
of the original and conjugate tangent lengths. -/
theorem PaperSurface.raw_end_has_oriented_global_isometric_conjugate (s:PaperSurface):
    let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
    IsCompact K ∧ ∃ S:ChartedSpace ℂ s.carrier,letI:=S
      ∃ cm:IsManifold 𝓘(ℂ,ℂ) ω s.carrier,letI:=cm
        ∃ N:s.carrier→Fin 3→ℝ,Continuous N ∧ (∀ p,N p ⬝ᵥ N p=1) ∧
        (∀ e∈atlas ℂ s.carrier,∀ z∈e.target,N (e.symm z)=harmonicChartNormal (s.position ∘ e.symm) z) ∧
        (∀ e∈atlas ℂ s.carrier,HarmonicImmersionChart s.position e) ∧
        ∃ Y:s.carrier→Fin 3→ℝ,∀ p:s.carrier,∃ r:ℝ,0<r ∧ ball (chartAt ℂ p p) r⊆(chartAt ℂ p).target ∧
          ∀ z∈ball (chartAt ℂ p p) r,(chartAt ℂ p).symm z∉K→
            DifferentiableAt ℝ (Y ∘ (chartAt ℂ p).symm) z ∧
            Injective (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z) ∧
            ∀ v:ℂ,fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z v=fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) z (-I*v) ∧
              ‖coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z v)‖=
                ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) z v)‖:=by
  classical
  obtain ⟨compact,S,cm,N,cont,unit,normal,charts,coords⟩:=s.raw_oriented_end_single_valued_complex_coordinates
  let _ :=S
  let _ :=cm
  choose W realPart domain using coords
  choose r rp inside eq using domain
  let Y:=fun x (k:Fin 3)=>(W k x).im
  refine ⟨compact,S,cm,N,cont,unit,normal,charts,Y,?_⟩
  intro p
  let ρ:=min (r 0 p) (min (r 1 p) (r 2 p))
  have pos:0<ρ:=lt_min (rp 0 p) (lt_min (rp 1 p) (rp 2 p))
  have sub (k:Fin 3):ρ≤r k p:=by
    fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  let e:=chartAt ℂ p
  refine ⟨ρ,pos,(ball_subset_ball (sub 0)).trans (inside 0 p),?_⟩
  intro z hz off
  let F:=s.position ∘ e.symm
  let c:=immersionComplexCoefficient F z
  have q (k:Fin 3):HasDerivAt (W k ∘ e.symm) (c k) z:=eq k p z (ball_subset_ball (sub k) hz) off
  let D:ℂ→L[ℝ](Fin 3→ℝ):=ContinuousLinearMap.pi (fun k=>imCLM.comp
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (c k)).restrictScalars ℝ))
  have dy:HasFDerivAt (Y ∘ e.symm) D z:=hasFDerivAt_pi.mpr (fun k=>imCLM.hasFDerivAt.comp z ((q k).hasFDerivAt.restrictScalars ℝ))
  have zt:=inside 0 p (ball_subset_ball (sub 0) hz)
  have data:=charts e (chart_mem_atlas ℂ p) z zt
  have dx:DifferentiableAt ℝ F z:=(analyticAt_pi_iff.mpr (fun k=>_root_.HarmonicAt.analyticAt (data.1 k))).differentiableAt
  have df: fderiv ℝ F z=nullRealDerivative c:=(immersionComplexCoefficient_hasFDerivAt dx).fderiv
  have ide (v:ℂ):D v=fderiv ℝ F z (-I*v):=by
    rw [df]
    funext k
    change (v*c k).im=((-I*v)*c k).re
    rw [mul_assoc]
    simp
  refine ⟨dy.differentiableAt,?_,?_⟩
  · intro u v same
    rw [dy.fderiv,ide,ide] at same
    exact mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (data.2.2 same)
  · intro v
    rw [dy.fderiv]
    refine ⟨ide v,?_⟩
    rw [ide,df]
    have nc:=immersionComplexCoefficient_null data.2.1
    have reg:=immersionComplexCoefficient_regular dx data.2.2
    rw [nullRealDerivative_euclidean_norm nc reg,nullRealDerivative_euclidean_norm nc reg]
    simp

theorem PaperSurface.raw_end_has_global_isometric_conjugate (s:PaperSurface):
    let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
    IsCompact K ∧ ∃ S:ChartedSpace ℂ s.carrier,letI:=S
      ∃ cm:IsManifold 𝓘(ℂ,ℂ) ω s.carrier,letI:=cm
        (∀ e∈atlas ℂ s.carrier,HarmonicImmersionChart s.position e) ∧
        ∃ Y:s.carrier→Fin 3→ℝ,∀ p:s.carrier,∃ r:ℝ,0<r ∧ ball (chartAt ℂ p p) r⊆(chartAt ℂ p).target ∧
          ∀ z∈ball (chartAt ℂ p p) r,(chartAt ℂ p).symm z∉K→
            DifferentiableAt ℝ (Y ∘ (chartAt ℂ p).symm) z ∧
            Injective (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z) ∧
            ∀ v:ℂ,fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z v=fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) z (-I*v) ∧
              ‖coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z v)‖=
                ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) z v)‖:=by

  obtain ⟨compact,S,cm,_,_,_,_,charts,h⟩:=s.raw_end_has_oriented_global_isometric_conjugate
  exact ⟨compact,S,cm,charts,h⟩

end
end TwoAxisHelicoid.Paper
