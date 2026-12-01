import TwoAxisHelicoid.OnePointPlaneCharts
import TwoAxisHelicoid.PrescribedPlanarSchoenflies

/-! Plane Schoenflies for actual proper embedded real lines, obtained
by actual one-point compactification and inversion outside the line. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem proper_lines_ambient_homeomorph
    (f g : ℝ → ℂ) (closedF : IsClosedEmbedding f) (closedG : IsClosedEmbedding g)
    (a b : ℂ) (outsideF : a∉range f) (outsideG : b∉range g) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ t, H (f t)=g t := by
  obtain ⟨φ,embeddedφ,coordinateφ⟩ := compactified_line_in_plane_chart f closedF a outsideF
  obtain ⟨ψ,embeddedψ,coordinateψ⟩ := compactified_line_in_plane_chart g closedG b outsideG
  obtain ⟨P,matching⟩ := planar_schoenflies_between_parametrizations φ ψ embeddedφ embeddedψ
  let H := (onePointPlaneChartChange a).trans
    (P.onePointCongr.trans (onePointPlaneChartChange b).symm)
  have aligned (p : OnePoint ℝ) : H (OnePoint.map f p)=OnePoint.map g p := by
    let z := onePointRealComplexCircle p
    have φvalue : (φ z : OnePoint ℂ)=onePointPlaneChartChange a (OnePoint.map f p) := by
      simpa only [z,Homeomorph.symm_apply_apply] using coordinateφ z
    have ψvalue : (ψ z : OnePoint ℂ)=onePointPlaneChartChange b (OnePoint.map g p) := by
      simpa only [z,Homeomorph.symm_apply_apply] using coordinateψ z
    change (onePointPlaneChartChange b).symm
      (P.onePointCongr (onePointPlaneChartChange a (OnePoint.map f p)))=_
    rw [← φvalue]
    change (onePointPlaneChartChange b).symm ((P (φ z) : ℂ) : OnePoint ℂ)=_
    rw [matching,ψvalue,Homeomorph.symm_apply_apply]
  have fixedInfinity : H OnePoint.infty=OnePoint.infty := aligned OnePoint.infty
  refine ⟨onePointHomeomorphFinitePart H fixedInfinity,?_⟩
  intro t
  apply OnePoint.coe_eq_coe.mp
  rw [onePointHomeomorphFinitePart_coe]
  exact aligned (t : OnePoint ℝ)

theorem proper_line_straightening (f : ℝ → ℂ) (closed : IsClosedEmbedding f)
    (a : ℂ) (outside : a∉range f) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ t : ℝ, H (f t)=(t : ℂ) := by
  apply proper_lines_ambient_homeomorph f Complex.ofReal closed
    Complex.isUniformEmbedding_ofReal.isClosedEmbedding a Complex.I outside
  rintro ⟨t,equal⟩
  have imag := congrArg Complex.im equal
  simp at imag

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.proper_lines_ambient_homeomorph
#print axioms TwoAxisHelicoid.proper_line_straightening
