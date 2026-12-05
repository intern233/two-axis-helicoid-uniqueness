import TwoAxisHelicoid.PaperVanishingCurvatureInOnePointedMaterialWindowForcesAConstantTangentPlaneOnAnActualOpenMinimalDisk
import TwoAxisHelicoid.PaperAnAffinePlaneContainingOneParameterGermOfTheActualPointedMinimalSurfaceContainsItsEntireSpatialTrace
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- In each fixed open physical neighborhood of each point of the proper nonflat
pointed plane, actual original materials carry a uniform positive curvature in
curvature units, along the given ultrafilter. The neighborhood may be arbitrarily
far from the initial curvature point and have arbitrarily small radius. -/
theorem CenteredOriginalPlaneCharts.actual_positive_curvature_in_every_spatial_window
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(bp:∀i,0<b i)(pr:IsProperMap F)(base:F 0=0)
    (side:∀n:E3,‖n‖=1→∀r>0,∃u:ℂ,‖F u‖<r ∧ 0 < inner ℝ (F u) n)
    (u:ℂ){R:ℝ}(rp:0<R):
    ∃η>0,∀ᶠ i in (l:Filter ℕ),∃w:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) w)) (F u)<R ∧
      η ≤ surfaceCurvatureScale (fun x=>b i • s.position x) w:=by
  classical
  by_contra! none
  let Q:=A.disk u
  let D:=ball (0:ℂ) (A.radius u)
  let p:D:=⟨0,mem_ball_self (A.positive u)⟩
  let G:=A.parameter u
  have start:F u=coordinateToEuclidean (Q.position 0):=(congrArg F (A.center u)).symm.trans (A.factor u p)
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨m,un,d,dp,dr,parallel⟩:=Q.locally_parallel_tangents_of_centered_curvature_decay bp normal rp (by
    intro η ep
    have fail:=none η ep
    filter_upwards [fail] with i small w close
    exact small w (start.symm ▸ close))
  let T:=innerSL ℝ m
  let h:=T (F u)
  let P:=T.comp coordinateToEuclidean
  let f:=P ∘ Q.position
  have der(z:ℂ)(hz:z∈ball 0 d):HasFDerivAt f (0:ℂ→L[ℝ]ℝ) z:=by
    have ht:=P.hasFDerivAt.comp z ((Q.analytic z (ball_subset_ball dr.le hz)).differentiableAt.hasFDerivAt)
    have e:P.comp (fderiv ℝ Q.position z)=0:=by
      ext v
      change inner ℝ m (coordinateToEuclidean (fderiv ℝ Q.position z v))=0
      exact (real_inner_comm _ _).trans (parallel z hz v)
    exact e ▸ ht
  have same(z:ℂ)(hz:z∈ball 0 d):f z=f 0:=isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0:ℂ) d).isPreconnected
    (fun w hw=>(der w hw).differentiableAt.differentiableWithinAt) (fun w hw=>(der w hw).fderiv) hz (mem_ball_self dp)
  have seed:∀ᶠ t in 𝓝 u,T (F t)=h:=by
    have nh:Filter.map G (𝓝 p)=𝓝 u:=((A.open_embedding u).map_nhds_eq p).trans (congrArg _ (A.center u))
    rw [←nh]
    have near:∀ᶠ (x:D) in 𝓝 p,(x:ℂ)∈ball 0 d:=continuous_subtype_val.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (show (p:ℂ)∈ball 0 d from mem_ball_self dp))
    change ∀ᶠ (x:D) in 𝓝 p,T (F (G x))=h
    filter_upwards [near] with x hx
    exact (congrArg T (A.factor u x)).trans ((same x hx).trans (congrArg T start.symm))
  have all:=A.affine_height_unique_continuation T h seed
  obtain ⟨z,eq⟩:=(A.surjective_heights_and_uniform_directional_excursions pr base side).1 m un (h+1)
  have vs:=all z
  change inner ℝ m (F z)=h at vs
  rw [real_inner_comm] at vs
  change inner ℝ (F z) m=h+1 at eq
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.actual_positive_curvature_in_every_spatial_window
