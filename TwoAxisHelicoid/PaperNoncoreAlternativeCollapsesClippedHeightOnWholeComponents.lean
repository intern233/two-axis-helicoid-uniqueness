import TwoAxisHelicoid.PaperAllBoundedAmbientComponentsHaveConstantOuterClippedHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace unitInterval NNReal ENNReal
/-- On the noncore alternative every connected component of a physical
observation ball has vanishing oscillation of clipped height, uniformly over
components. There is no intrinsic length restriction. -/
theorem original_core_connectivity_or_ambient_components_have_no_outer_height_crossing
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃(R:ℕ→ℝ)(p:ℕ→s.carrier)(n:E3),let d:=fun i=>‖X (p i)‖
        let V:=fun i=>connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i)
        ‖n‖=1 ∧ (∀i,0<R i) ∧ (∀i,0<d i) ∧ Tendsto R atTop atTop ∧ Tendsto d atTop atTop ∧
        Tendsto (fun i=>d i/R i) atTop (𝓝 0) ∧ (∀i,p i∉connectedComponentIn (X ⁻¹' ball 0 (R i)) core) ∧
        (∀i q,q∈V i→d i≤‖X q‖) ∧
        (∀x:E3,inner ℝ x n=1→∀ρ:ℝ,0<ρ→∀ᶠ i in atTop,∃q∈V i,dist ((d i)⁻¹ • X q) x<ρ) ∧
        (∀x:E3,1< inner ℝ x n→∃r>0,∀η:ℝ,0<η→∀ᶠ i in atTop,∀q:s.carrier,
          dist ((d i)⁻¹ • X q) x<r→surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q<η) ∧
        (∀A ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀q w:s.carrier,let Y:=fun z=>(d i)⁻¹ • X z
          w∈connectedComponentIn (Y ⁻¹' ball 0 A) q→
          |max (inner ℝ (Y w) n) 1-max (inner ℝ (Y q) n) 1|<ε):=by
  intro X
  rcases original_core_connectivity_or_all_outer_material_gauss_lines_converge s core normal with done|⟨R,p,n,unit,rp,dp,rg,dg,ratio,miss,minimal,plane,cap,gauss⟩
  · exact Or.inl done
  right
  refine ⟨R,p,n,unit,rp,dp,rg,dg,ratio,miss,minimal,plane,cap,?_⟩
  exact outer_gauss_collapses_clipped_height_on_all_ambient_ball_components s normal _ (fun i=>inv_pos.mpr (dp i)) unit gauss
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_connectivity_or_ambient_components_have_no_outer_height_crossing
