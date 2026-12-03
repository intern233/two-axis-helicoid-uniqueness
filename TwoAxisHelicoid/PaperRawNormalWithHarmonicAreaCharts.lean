import TwoAxisHelicoid.PaperTrueHarmonicParametersForArea

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Matrix Manifold Laplacian InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace
open DifferentialGeometry

/-- A common geometric unit normal and genuine harmonic parameters at
every original point, all viewed using the supplied real manifold structure. -/
theorem PaperSurface.raw_normal_with_physical_harmonic_parameters (s:PaperSurface):
    ∃ N:s.carrier→E3,Continuous N ∧ (∀ p,‖N p‖=1) ∧
      (∀ p v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0) ∧
      ∀ p,∃ q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞,∃ z∈q.source,q z=p ∧
      (∀ w∈q.source,(∀ k,HarmonicAt (fun y=>s.position (q y) k) w) ∧
        ConformalCoordinateDerivatives (s.position ∘ q) w ∧ Injective (fderiv ℝ (s.position ∘ q) w)) ∧
      N (q z)=coordinateToEuclidean (harmonicChartNormal (s.position ∘ q) z) := by
  have original (R:s.carrier→Fin 3→ℝ)
      (ho:∀ (P:ℂ→s.carrier) (u:ℂ),DifferentiableAt ℝ (s.position ∘ P) u→∀ v:ℂ,
        fderiv ℝ (s.position ∘ P) u v ⬝ᵥ R (P u)=0):∀ p v,inner ℝ
      (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v))
      (coordinateToEuclidean (R p))=0 := by
    intro p v
    let e:=chartAt ℂ p
    have h:=mem_chart_source ℂ p
    have dx:DifferentiableAt ℝ (s.position ∘ e.symm) (e p):=(s.regular_charts p (e p) (e.map_source h)).1.differentiableAt (by simp)
    have o:=ho e.symm (e p) dx v
    rw [e.left_inv h] at o
    exact (disk_cartesian_inner _ _).trans o
  obtain ⟨_,S,cm,R,ct,unit,normal,charts,_⟩:=s.raw_end_has_oriented_global_isometric_conjugate
  have chooseChart (p:s.carrier):∃ e:OpenPartialHomeomorph s.carrier ℂ,p∈e.source ∧
      HarmonicImmersionChart s.position e ∧ ∀ w∈e.target,R (e.symm w)=harmonicChartNormal (s.position ∘ e.symm) w:=by
    let _ := S
    let _ := cm
    exact ⟨chartAt ℂ p,mem_chart_source ℂ p,charts _ (chart_mem_atlas ℂ p),normal _ (chart_mem_atlas ℂ p)⟩
  refine ⟨coordinateToEuclidean ∘ R,coordinateToEuclidean.continuous.comp ct,?_,?_,?_⟩
  · intro p
    have eq:=disk_cartesian_inner (R p) (R p)
    rw [real_inner_self_eq_norm_sq,unit] at eq
    change ‖coordinateToEuclidean (R p)‖=1
    nlinarith only [eq,norm_nonneg (coordinateToEuclidean (R p))]
  · exact original R (harmonic_atlas_normal_orthogonal_all_real_parameters s.closedEmbedding.isEmbedding charts normal)
  · intro p
    obtain ⟨e,ep,geom,ng⟩:=chooseChart p
    obtain ⟨q,eq,src⟩:=s.actual_harmonic_parameter_as_original_diffeo e geom
    let z:=e p
    have w:z∈e.target:=e.map_source ep
    refine ⟨q,z,src.symm ▸ w,?_,?_,?_⟩
    · rw [eq,e.left_inv ep]
    · rw [src,eq]
      exact geom
    · change coordinateToEuclidean (R ((q:ℂ→s.carrier) z))=_
      rw [eq,ng z w]
end TwoAxisHelicoid.Paper
