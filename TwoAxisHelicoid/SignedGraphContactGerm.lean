import TwoAxisHelicoid.GraphLevelSignFactor
import TwoAxisHelicoid.GraphLeafTransverseDirection
import TwoAxisHelicoid.MinimalContactSheet

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Laplacian

/-- At tangency to a minimal graph leaf, its actual ambient defining
function on the first surface is a nonzero continuous factor times an
analytic planar drift solution. In particular this identifies the
signs on both sides, in addition to identifying the intersection set. -/
theorem signed_graph_contact_drift_germ
    {X Y : ℂ → Fin 3 → ℝ} {a b : ℂ} {L : (Fin 3 → ℝ) → ℝ}
    (hx : ∀ᶠ z in 𝓝 a,
      (∀ j, HarmonicAt (fun u => X u j) z) ∧ ConformalCoordinateDerivatives X z)
    (hy : ∀ᶠ z in 𝓝 b,
      (∀ j, HarmonicAt (fun u => Y u j) z) ∧ ConformalCoordinateDerivatives Y z)
    (regular : Function.Injective (fderiv ℝ X a)) (meet : X a=Y b)
    (tangent : ∀ v, ∃ w, fderiv ℝ X a v=fderiv ℝ Y b w)
    (minor : fderiv ℝ Y b 1 0*fderiv ℝ Y b I 1-
      fderiv ℝ Y b 1 1*fderiv ℝ Y b I 0≠0)
    (analyticL : AnalyticAt ℝ L (X a)) (noncritical : fderiv ℝ L (X a)≠0)
    (leaf : ∀ᶠ w in 𝓝 b, L (Y w)=L (X a)) :
    ∃ f A B k : ℂ → ℝ, AnalyticAt ℝ f a ∧ f a=0 ∧ fderiv ℝ f a=0 ∧
      ContinuousAt A a ∧ ContinuousAt B a ∧ ContinuousAt k a ∧ k a≠0 ∧
      (∀ᶠ z in 𝓝 a, (Δ f) z=A z*planePartial 1 f z+B z*planePartial I f z) ∧
      (∀ᶠ z in 𝓝 a, L (X z)-L (X a)=f z*k z) := by
  let P := spatialGraphProjection 0 1
  let F := fun p : ℝ × ℂ => Y p.2
  let point := P (Y b)
  have ax : AnalyticAt ℝ X a := analyticAt_pi_iff.mpr
    (fun j => _root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j))
  have ay : AnalyticAt ℝ Y b := analyticAt_pi_iff.mpr
    (fun j => _root_.HarmonicAt.analyticAt (hy.self_of_nhds.1 j))
  have af : AnalyticAt ℝ F (0,b) := ay.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt _)
  obtain ⟨G⟩ := exists_analytic_contact_sheet af (spatialGraphProjection_injective _ 0 1 minor)
  let g := fun w : ℂ => G.height (0,w)
  let inv := fun w : ℂ => G.inv (0,w)
  have an : AnalyticAt ℝ g point := (G.analytic_height af).comp
    (analyticAt_const.prod analyticAt_id)
  have pin : P (X a)=point := congrArg P meet
  have ag : AnalyticAt ℝ g (P (X a)) := by
    rw [pin]
    exact an
  have mY : horizontalMinor (planePartial 1 Y b) (planePartial I Y b)≠0 := by
    simpa only [horizontalMinor,planePartial,mul_comm (fderiv ℝ Y b I 0) _] using minor
  have pde : ∀ᶠ w in 𝓝 (P (X a)), cartesianMinimalGraphOperator g w=0 := by
    rw [pin]
    exact G.minimal_graph af hy mY
  let f := immersionGraphDifference X g
  obtain ⟨A,B,ca,cb,equation⟩ := harmonic_immersion_graph_difference_local_drift hx regular ag pde
  have fixed (w : ℂ) : ContinuousAt (fun w : ℂ => ((0:ℝ),w)) w :=
    continuousAt_const.prodMk continuousAt_id
  have center : inv point=b := G.center
  have height : g point=Y b 2 := congrArg (fun v => Y v 2) center
  have left : ∀ᶠ y in 𝓝 b, inv (P (Y y))=y := (fixed b).eventually G.left_inv
  have right : ∀ᶠ w in 𝓝 point, P (Y (inv w))=w := (fixed point).eventually G.right_inv
  have invt : Tendsto inv (𝓝 point) (𝓝 b) :=
    center ▸ (G.analytic.comp (analyticAt_const.prod analyticAt_id)).continuousAt.tendsto
  let D : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2-(fderiv ℝ g point).comp P
  have derivative (Z : ℂ → Fin 3 → ℝ) (z : ℂ) (az : AnalyticAt ℝ Z z)
      (pz : P (Z z)=point) :
      HasFDerivAt (immersionGraphDifference Z g) (D.comp (fderiv ℝ Z z)) z := by
    have project := P.hasFDerivAt.comp z az.differentiableAt.hasFDerivAt
    have grad : HasFDerivAt g (fderiv ℝ g point) (P (Z z)) := by
      rw [pz]
      exact an.differentiableAt.hasFDerivAt
    exact ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
      az.differentiableAt.hasFDerivAt).sub (grad.comp z project)
  have zeroY : immersionGraphDifference Y g =ᶠ[𝓝 b] 0 := by
    filter_upwards [left] with y hy
    exact sub_eq_zero.mpr (congrArg (fun v => Y v 2) hy.symm)
  have nullY : D.comp (fderiv ℝ Y b)=0 :=
    (derivative Y b ay rfl).fderiv.symm.trans (zeroY.fderiv_eq.trans (by simp))
  have flat : fderiv ℝ f a=0 := by
    rw [show fderiv ℝ f a=_ from (derivative X a ax pin).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,equal⟩ := tangent v
    change D (fderiv ℝ X a v)=0
    rw [equal]
    exact congrArg (fun T : ℂ →L[ℝ] ℝ => T w) nullY
  have onGraph : g (P (X a))=X a 2 :=
    (congrArg g pin).trans (height.trans (congrFun meet 2).symm)
  have zeroGraph : ∀ᶠ w in 𝓝 point, L (graphCartesianPoint g (0,w))=L (X a) := by
    filter_upwards [right,invt.eventually leaf] with w projected value
    have equal : graphCartesianPoint g (0,w)=Y (inv w) := by
      ext j
      fin_cases j
      · exact (congrArg Complex.re projected).symm
      · exact (congrArg Complex.im projected).symm
      · change g w+0=Y (inv w) 2
        rw [add_zero]
        rfl
    rw [equal]
    exact value
  have vertical : fderiv ℝ L (X a) (![0,0,1])≠0 := by
    have result := graph_leaf_scalar_vertical_derivative_ne ay (meet ▸ analyticL)
      (spatialGraphProjection_injective _ 0 1 minor) (meet ▸ noncritical) leaf
    simpa only [←meet] using result
  have scalarGraph : ∀ᶠ w in 𝓝 (P (X a)), L (graphCartesianPoint g (0,w))=L (X a) := by
    rw [pin]
    exact zeroGraph
  obtain ⟨K,continuousK,nonzeroK,factor,_⟩ :=
    graph_level_nonzero_factor ag analyticL onGraph scalarGraph vertical
  refine ⟨f,A,B,K ∘ X,immersionGraphDifference_analytic ax ag,
    sub_eq_zero.mpr onGraph.symm,flat,ca,cb,continuousK.comp ax.continuousAt,nonzeroK,equation,?_⟩
  exact ax.continuousAt.eventually factor

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.signed_graph_contact_drift_germ
