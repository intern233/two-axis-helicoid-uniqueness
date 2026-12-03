import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness
import TwoAxisHelicoid.ActualFiniteGaussCurvature
import TwoAxisHelicoid.FiniteGaussSphericalEstimate
import Mathlib.Analysis.Analytic.Uniqueness
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

theorem normalized_gauss_plane_normal_choices (g:ℂ) (n:E3) (un:‖n‖=1)
    (orth:∀ v:ℂ, ⟪coordinateToEuclidean (nullRealDerivative (finiteGaussTriple g 1) v),n⟫_ℝ=0) :
    coordinateToEuclidean (finiteGaussNormal g)=n ∨ coordinateToEuclidean (finiteGaussNormal g)=-n := by
  let D:=nullRealDerivative (finiteGaussTriple g 1)
  let E:=coordinateToEuclidean.comp D
  have inj:Injective E := by
    intro v w h
    have z:E (v-w)=0 := by rw [map_sub,h,sub_self]
    have hs:=finite_gauss_differential_speed g (v-w)
    change ‖E (v-w)‖=(1+normSq g)/2*‖v-w‖ at hs
    rw [z,norm_zero] at hs
    have hp:(1+normSq g)/2≠0:=by have t:=normSq_nonneg g;positivity
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left hp))
  have fd : fderiv ℝ (fun z=>D z) 0=D:=D.hasFDerivAt.fderiv
  have reg:Injective (fderiv ℝ (fun z=>D z) 0):=by rw [fd];exact fun _ _ h=>inj (congrArg coordinateToEuclidean h)
  let O:=euclideanUnitChartNormal (fun z=>D z) 0
  have oform:O=coordinateToEuclidean (finiteGaussNormal g):=by
    rw [show O=euclideanUnitChartNormal (fun z=>D z) 0 from rfl,euclidean_chart_normal_eq_unitCross,fd]
    exact congrArg coordinateToEuclidean (finiteGaussTriple_oriented_unit_normal _ one_ne_zero)
  let e:OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have onorm (z:ℂ):⟪E z,O⟫_ℝ=0 := by
    apply (chartEuclideanTangent_iff_unitNormal (F:=fun z=>D z) (e:=e) reg (E z)).mp
    exact ⟨z,congrArg (fun F:ℂ →L[ℝ] (Fin 3→ℝ)=>coordinateToEuclidean (F z)) fd⟩
  rw [←oform]
  exact regular_plane_unit_normal_choices inj un (euclideanUnitChartNormal_unit reg) orth onorm

/-- The normalization fixing the horizontal complex differential makes
the developing map of a flat germ affine throughout its parameter disk. -/
theorem analytic_normalized_gauss_constant_of_flat_germ {g:ℂ→ℂ} {r:ℝ} (rp:0<r)
    (analytic:AnalyticOnNhd ℂ g (ball 0 r)) {n:E3} (un:‖n‖=1)
    (near:∀ᶠ z in 𝓝 (0:ℂ),∀ v:ℂ, ⟪coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (g z) 1) v),n⟫_ℝ=0) :
    EqOn g (fun _=>g 0) (ball 0 r) := by
  let F:=coordinateToEuclidean ∘ finiteGaussNormal
  have inj:Injective F := by
    intro u v h
    have d:=finite_gauss_chord_distance u v
    change ‖F u-F v‖^2*(1+normSq u)*(1+normSq v)=4*‖u-v‖^2 at d
    rw [h,sub_self,norm_zero] at d
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-v)]))
  have distinct:n≠-n:=by
    intro e
    have eq:(2:ℝ) • n=0:=by rw [two_smul];exact (congrArg (fun t=>t+n) e).trans (neg_add_cancel _)
    have nz:n=0:=(smul_eq_zero.mp eq).resolve_left (by norm_num)
    rw [nz,norm_zero] at un;norm_num at un
  have z0:(0:ℂ)∈ball 0 r:=mem_ball_self rp
  have cont:ContinuousAt (fun z=>F (g z)) 0:=finite_gauss_normal_lipschitz.continuous.continuousAt.comp (analytic 0 z0).continuousAt
  have values:∀ᶠ z in 𝓝 (0:ℂ),F (g z)=n ∨ F (g z)=-n:=near.mono fun z h=>normalized_gauss_plane_normal_choices (g z) n un h
  have germ:g=ᶠ[𝓝 0] fun _=>g 0 := by
    rcases mem_of_mem_nhds values with atZero|atZero
    · have skip:F (g 0)∈({-n}:Set E3)ᶜ:=by rw [atZero];exact distinct
      filter_upwards [values,cont (isClosed_singleton.isOpen_compl.mem_nhds skip)] with z hz away
      exact inj ((hz.resolve_right away).trans atZero.symm)
    · have skip:F (g 0)∈({n}:Set E3)ᶜ:=by rw [atZero];exact Ne.symm distinct
      filter_upwards [values,cont (isClosed_singleton.isOpen_compl.mem_nhds skip)] with z hz away
      exact inj ((hz.resolve_left away).trans atZero.symm)
  exact analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected z0 germ
end
end TwoAxisHelicoid.Paper
