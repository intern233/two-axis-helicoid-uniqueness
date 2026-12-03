import TwoAxisHelicoid.BernsteinBreinerConformalFilling

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology OnePoint Manifold ContDiff

/-- Restrict the exact centered chart of a punctured compact model.
The restricted parameter has the same germ of the actual position map
as the author's chart on the original compact Riemann surface. -/
theorem identified_conformal_pole_filling
    {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ,ℂ) ω N]
    (b : M) (p : N) (j : M ≃ₜ {q : N // q≠p})
    (hj : IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun x => (j x).1))
    (χ : OpenPartialHomeomorph N ℂ) (hχ : χ∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω N)
    (hp : p∈χ.source) (h0 : χ p=0) (X : M → Fin 3 → ℝ) (Z : N → Fin 3 → ℝ)
    (agrees : ∀ x, Z (j x).1=X x)
    (hh : MeromorphicAt (fun z => immersionComplexCoefficient (Z ∘ χ.symm) z 2) 0)
    (hho : meromorphicOrderAt (fun z => immersionComplexCoefficient (Z ∘ χ.symm) z 2) 0= -2)
    (hg : MeromorphicAt (immersionGaussLogDerivative (Z ∘ χ.symm)) 0)
    (hgo : meromorphicOrderAt (immersionGaussLogDerivative (Z ∘ χ.symm)) 0= -2) :
    ∃ A : GeometricDoublePoleEnd X,
      (∀ x : M, A.endChart.coord x=χ (j x).1) ∧
      X ∘ A.endChart.coord.symm =ᶠ[𝓝[≠] (0:ℂ)] Z ∘ χ.symm := by
  obtain ⟨S,hm,D,finite,infty,inc⟩ := abstract_punctured_conformal_filling p j hj
  let _ := S
  let _ := hm
  let d := D.toHomeomorph.toOpenPartialHomeomorph.trans χ
  have hd : d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω (OnePoint M) := by
    apply d.mem_maximalAtlas_of_contMDiffOn
    · intro x hx
      exact ((contMDiffAt_of_mem_maximalAtlas hχ hx.2).comp x D.contMDiff.contMDiffAt).contMDiffWithinAt
    · intro z hz
      exact (D.symm.contMDiff.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas hχ hz.1)).contMDiffWithinAt
  have endDomain : D (∞ : OnePoint M)∈χ.source := infty.symm ▸ hp
  have dp : (∞ : OnePoint M)∈d.source := ⟨mem_univ _,endDomain⟩
  have center : d (∞ : OnePoint M)=0 := (congrArg χ infty).trans h0
  obtain ⟨E,left,src,right⟩ := compact_point_chart_gives_punctured_end b d dp center
  have hol : E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := by
    apply E.coord.mem_maximalAtlas_of_contMDiffOn
    · intro x hx
      have co := (contMDiffAt_of_mem_maximalAtlas hd (src x hx)).comp x (inc x).contMDiffAt
      exact (co.congr_of_eventuallyEq (Eventually.of_forall left)).contMDiffWithinAt
    · intro z hz
      have target : z∈d.target := by
        have h := d.map_source (src _ (E.coord.map_target hz))
        rwa [←left,E.coord.right_inv hz] at h
      have co := ((right z hz) ▸ conformal_filling_finite_projection inc b (E.coord.symm z)).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hd target)
      apply ContMDiffAt.contMDiffWithinAt
      apply co.congr_of_eventuallyEq
      filter_upwards [E.coord.open_target.mem_nhds hz] with w hw
      exact congrArg (fun a : OnePoint M => a.elim b id) (right w hw)
  have direct (x : M) : E.coord x=χ (j x).1 := (left x).trans (congrArg χ (finite x))
  have near : X ∘ E.coord.symm =ᶠ[𝓝[≠] (0:ℂ)] Z ∘ χ.symm := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)] with z ne small
    have hz := E.mem_target_of_ball_ne small ne
    let x := E.coord.symm z
    have eq : (j x).1=χ.symm z := by
      calc
        (j x).1=D (x : OnePoint M) := (finite x).symm
        _=D (d.symm z) := congrArg D (right z hz)
        _=χ.symm z := D.apply_symm_apply _
    exact (agrees x).symm.trans (congrArg Z eq)
  obtain ⟨co,log⟩ := spatial_equal_germ_end_coefficients near
  have height := co.fun_comp (fun a => a 2)
  exact ⟨⟨E,hol,hh.congr height.symm,(meromorphicOrderAt_congr height).trans hho,
    hg.congr log.symm,(meromorphicOrderAt_congr log).trans hgo⟩,direct,near⟩

end TwoAxisHelicoid
