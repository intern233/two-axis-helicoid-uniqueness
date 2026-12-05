import TwoAxisHelicoid.PaperEveryActualTwoAxisGaussImageAtEveryDistanceEscapesThePolesOfAnyPrescribedDirection
import TwoAxisHelicoid.PaperHalfTurnWeierstrass
import TwoAxisHelicoid.ComplexEndOnePointCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace OnePoint
/-- No value on the actual compact Gauss sphere is the limiting normal
at infinity of an original embedded two-axis punctured torus. -/
theorem the_original_sphere_valued_gauss_map_has_no_limit_at_the_end
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (ax:x1Axis⊆M)(az:x3Axis⊆M)(w:OnePoint ℂ):
    ¬Tendsto (paperSphereGaussOn N normal.unit) (cocompact M) (𝓝 w):=by
  intro limit
  let n:GaussUnitSphere:=gaussSphereHomeomorph w
  let F:=fun q:M=>N q
  have nlim:Tendsto F (cocompact M) (𝓝 (n:E3)):=by
    have back:=continuous_subtype_val.continuousAt.tendsto.comp ((gaussSphereHomeomorph.continuous.continuousAt (x:=w)).tendsto.comp limit)
    apply back.congr'
    apply Eventually.of_forall
    intro q
    change ((gaussSphereHomeomorph (sphereGauss _)):E3)=N q
    rw [sphereGauss,Homeomorph.apply_symm_apply]
  have small:∀ᶠ q in cocompact M,dist (F q) (n:E3)<1/32:=nlim (ball_mem_nhds _ (by norm_num))
  obtain ⟨K,compact,near⟩:=mem_cocompact.mp small
  obtain ⟨B,bound⟩:=(compact.image continuous_subtype_val.norm).bddAbove
  obtain ⟨q,far,esc,_⟩:=arbitrarily_far_actual_two_axis_material_points_escape_each_prescribed_pair_of_spherical_poles
    hm normal ax az (n:E3) (gaussUnitSphere_norm n) (B+1)
  have out:q∉K:=fun inside=>by have b:=bound (mem_image_of_mem (fun p:M=>‖(p:E3)‖) inside);linarith
  have hq:dist (F q) (n:E3)<1/32:=near out
  exact (not_lt_of_ge esc) (by simpa only [F,dist_eq_norm] using hq)

/-- The same statement holds in every conformal or topological
punctured disk coordinate, without assuming anything about either
Weierstrass differential. In particular the sphere-valued holomorphic
Gauss map has an essential singularity at every filled end. -/
theorem the_genuine_gauss_sphere_has_no_limit_in_any_actual_puncture_coordinate
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (ax:x1Axis⊆M)(az:x3Axis⊆M)(E:PuncturedComplexEnd M)(w:OnePoint ℂ):
    ¬Tendsto (paperSphereGaussOn N normal.unit ∘ E.coord.symm) (𝓝[≠] (0:ℂ)) (𝓝 w):=by
  intro limit
  apply the_original_sphere_valued_gauss_map_has_no_limit_at_the_end hm normal ax az w
  have src:∀ᶠ q in cocompact M,q∈E.coord.source:=by simpa using E.compact_core.compl_mem_cocompact
  have chart:Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,src.mono (fun _ h=> E.coord_ne_zero h)⟩
  apply (limit.comp chart).congr'
  filter_upwards [src] with q hq
  simp only [comp_apply,E.coord.left_inv hq]

theorem no_continuous_extension_of_the_genuine_gauss_sphere_across_the_one_added_point
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (ax:x1Axis⊆M)(az:x3Axis⊆M)(g:OnePoint M→OnePoint ℂ)
    (agree:∀q:M,g (q:OnePoint M)=paperSphereGaussOn N normal.unit q):¬ContinuousAt g OnePoint.infty:=by
  intro cont
  apply the_original_sphere_valued_gauss_map_has_no_limit_at_the_end hm normal ax az (g OnePoint.infty)
  have tends:Tendsto (OnePoint.some:M→OnePoint M) (cocompact M) (𝓝 OnePoint.infty):=Filter.coclosedCompact_eq_cocompact (X:=M) ▸ OnePoint.tendsto_coe_infty
  exact (cont.tendsto.comp tends).congr' (Eventually.of_forall agree)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_sphere_valued_gauss_map_has_no_limit_at_the_end
#print axioms TwoAxisHelicoid.Paper.the_genuine_gauss_sphere_has_no_limit_in_any_actual_puncture_coordinate
#print axioms TwoAxisHelicoid.Paper.no_continuous_extension_of_the_genuine_gauss_sphere_across_the_one_added_point
