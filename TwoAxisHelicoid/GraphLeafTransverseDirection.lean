import TwoAxisHelicoid.RegularGraphCoordinates

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology
open scoped Topology ContDiff

/-- A nonzero covector vanishing on a graph tangent plane cannot
vanish on the remaining Cartesian direction. This derives the
transverse direction from the actual plane and covector. -/
theorem graph_tangent_annihilator_vertical_ne
    {D : ℂ →L[ℝ] (Fin 3 → ℝ)} {L : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (projection : Function.Injective ((spatialGraphProjection 0 1).comp D))
    (nonzero : L≠0) (tangent : L.comp D=0) : L (![0,0,1])≠0 := by
  intro verticalZero
  apply nonzero
  apply ContinuousLinearMap.ext
  intro Q
  have surjective : Function.Surjective ((spatialGraphProjection 0 1).comp D) :=
    LinearMap.injective_iff_surjective.mp projection
  obtain ⟨v,equal⟩ := surjective (spatialGraphProjection 0 1 Q)
  have real : D v 0=Q 0 := congrArg Complex.re equal
  have imag : D v 1=Q 1 := congrArg Complex.im equal
  have decomposition : Q=D v+(Q 2-D v 2) • (![0,0,1] : Fin 3 → ℝ) := by
    ext j
    fin_cases j
    · simpa using real.symm
    · simpa using imag.symm
    · change Q 2=D v 2+(Q 2-D v 2)*1
      ring
  have zero : L (D v)=0 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) tangent
  change L Q=0
  rw [decomposition,map_add,map_smul,zero,verticalZero,smul_zero,add_zero]

/-- The defining scalar of a regular level surface has nonzero
vertical derivative in any valid graph coordinate system for its
tangent plane. -/
theorem graph_leaf_scalar_vertical_derivative_ne
    {Y : ℂ → Fin 3 → ℝ} {L : (Fin 3 → ℝ) → ℝ} {b : ℂ} {a : ℝ}
    (analyticY : AnalyticAt ℝ Y b) (analyticL : AnalyticAt ℝ L (Y b))
    (projection : Function.Injective ((spatialGraphProjection 0 1).comp (fderiv ℝ Y b)))
    (nonzero : fderiv ℝ L (Y b)≠0)
    (leaf : ∀ᶠ w in 𝓝 b, L (Y w)=a) :
    fderiv ℝ L (Y b) (![0,0,1])≠0 := by
  apply graph_tangent_annihilator_vertical_ne projection nonzero
  have derivative := analyticL.differentiableAt.hasFDerivAt.comp b
    analyticY.differentiableAt.hasFDerivAt
  have equal : L ∘ Y=ᶠ[𝓝 b] (fun _ : ℂ => a) := leaf
  exact derivative.fderiv.symm.trans (equal.fderiv_eq.trans (by simp))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.graph_leaf_scalar_vertical_derivative_ne
