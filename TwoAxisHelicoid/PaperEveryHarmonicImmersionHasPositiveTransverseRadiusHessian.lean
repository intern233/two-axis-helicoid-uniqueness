import TwoAxisHelicoid.SurfaceDotLaplacian
import TwoAxisHelicoid.PaperHarmonicGeometry
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Matrix InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

/-- At every point of a genuine harmonic immersion the squared physical
radius is real analytic and has strictly positive second derivative in
at least one of the two real coordinate directions. -/
theorem positive_transverse_squared_radius_in_genuine_harmonic_chart
    {X:ℂ→Fin 3→ℝ}{p:ℂ}(harm:∀j:Fin 3,HarmonicAt (fun w=>X w j) p)
    (imm:Injective (fderiv ℝ X p)):
    let f:=fun w=>‖coordinateToEuclidean (X w)‖^2
    AnalyticAt ℝ f p ∧ (0<planePartial 1 (planePartial 1 f) p ∨ 0<planePartial I (planePartial I f) p):=by
  intro f
  have dots(v:Fin 3→ℝ):‖coordinateToEuclidean v‖^2=v ⬝ᵥ v:=by
    rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  have idf:f=(fun w=>X w ⬝ᵥ X w):=funext (fun w=>dots (X w))
  have ax:AnalyticAt ℝ X p:=analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (harm j))
  have af:AnalyticAt ℝ f p:=by
    rw [idf]
    exact (spatialDotBilinear.analyticAt_bilinear (X p,X p)).comp₂ ax ax
  refine ⟨af,?_⟩
  have lx:(Δ X) p=0:=(spatial_harmonic_of_coordinates harm).2.self_of_nhds
  have lap:0<(Δ f) p:=by
    rw [idf,spatial_laplacian_dot ax ax,lx,dotProduct_zero,zero_dotProduct,zero_add,zero_add,←dots,←dots]
    have nz:planePartial 1 X p≠0:=fun h=>one_ne_zero (imm (h.trans (map_zero _).symm))
    have non:coordinateToEuclidean (planePartial 1 X p)≠0:=fun h=>nz (surfaceCartesianEquiv.symm.injective (h.trans (map_zero _).symm))
    positivity
  rw [laplacian_plane_partials af] at lap
  by_cases first:0<planePartial 1 (planePartial 1 f) p
  · exact Or.inl first
  · exact Or.inr (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_transverse_squared_radius_in_genuine_harmonic_chart

