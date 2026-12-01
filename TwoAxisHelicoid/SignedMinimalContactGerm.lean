import TwoAxisHelicoid.SignedGraphContactGerm
import TwoAxisHelicoid.ContactProjectionMinor

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Laplacian

/-- The signed scalar drift representation in arbitrary Cartesian
coordinates. A valid graph direction is selected from the common
actual tangent plane; it is not an additional hypothesis. -/
theorem tangent_minimal_signed_scalar_germ
    {X Y : ℂ → Fin 3 → ℝ} {a b : ℂ} {L : (Fin 3 → ℝ) → ℝ}
    (hx : ∀ᶠ z in 𝓝 a,
      (∀ j, HarmonicAt (fun u => X u j) z) ∧ ConformalCoordinateDerivatives X z)
    (hy : ∀ᶠ z in 𝓝 b,
      (∀ j, HarmonicAt (fun u => Y u j) z) ∧ ConformalCoordinateDerivatives Y z)
    (ix : Function.Injective (fderiv ℝ X a)) (iy : Function.Injective (fderiv ℝ Y b))
    (meet : X a=Y b) (same : (fderiv ℝ X a).range=(fderiv ℝ Y b).range)
    (analyticL : AnalyticAt ℝ L (X a)) (noncritical : fderiv ℝ L (X a)≠0)
    (leaf : ∀ᶠ w in 𝓝 b, L (Y w)=L (X a)) :
    ∃ f A B k : ℂ → ℝ, AnalyticAt ℝ f a ∧ f a=0 ∧ fderiv ℝ f a=0 ∧
      ContinuousAt A a ∧ ContinuousAt B a ∧ ContinuousAt k a ∧ k a≠0 ∧
      (∀ᶠ z in 𝓝 a, (Δ f) z=A z*planePartial 1 f z+B z*planePartial I f z) ∧
      (∀ᶠ z in 𝓝 a, L (X z)-L (X a)=f z*k z) := by
  obtain ⟨σ,_,minor⟩ := common_coordinate_minor_of_tangent_eq _ _ ix iy same
  let T := (LinearEquiv.funCongrLeft ℝ ℝ σ).toContinuousLinearEquiv
  let L' := L ∘ T.symm
  have transformed (Z : ℂ → Fin 3 → ℝ) {z : ℂ}
      (hz : (∀ j, HarmonicAt (fun u => Z u j) z) ∧ ConformalCoordinateDerivatives Z z) :
      (∀ j, HarmonicAt (fun u => (T ∘ Z) u j) z) ∧ ConformalCoordinateDerivatives (T ∘ Z) z :=
    ⟨fun j => hz.1 (σ j),conformal_reindex_coordinates σ hz.2⟩
  have derivative (Z : ℂ → Fin 3 → ℝ) {z : ℂ}
      (hz : ∀ j, HarmonicAt (fun u => Z u j) z) :
      fderiv ℝ (T ∘ Z) z=(T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).comp (fderiv ℝ Z z) :=
    (T.hasFDerivAt.comp z (analyticAt_pi_iff.mpr
      (fun j => _root_.HarmonicAt.analyticAt (hz j))).differentiableAt.hasFDerivAt).fderiv
  have dx := derivative X hx.self_of_nhds.1
  have dy := derivative Y hy.self_of_nhds.1
  have tangent (v : ℂ) : ∃ w, fderiv ℝ (T ∘ X) a v=fderiv ℝ (T ∘ Y) b w := by
    have member : fderiv ℝ X a v∈(fderiv ℝ Y b).range := by
      rw [←same]
      exact ⟨v,rfl⟩
    obtain ⟨w,equal⟩ := member
    exact ⟨w,by rw [dx,dy]; exact congrArg T equal.symm⟩
  have baseAnalytic : AnalyticAt ℝ L (T.symm (T (X a))) := by
    simpa only [T.symm_apply_apply] using analyticL
  have scalarAnalytic : AnalyticAt ℝ L' (T (X a)) :=
    baseAnalytic.comp (T.symm.analyticAt _)
  have scalarDerivative : fderiv ℝ L' (T (X a))=
      (fderiv ℝ L (X a)).comp (T.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := by
    have h := baseAnalytic.differentiableAt.hasFDerivAt.comp (T (X a)) T.symm.hasFDerivAt
    simpa only [T.symm_apply_apply] using h.fderiv
  have scalarNoncritical : fderiv ℝ L' (T (X a))≠0 := by
    intro zero
    apply noncritical
    apply ContinuousLinearMap.ext
    intro v
    change (fderiv ℝ L (X a)) v=0
    have equal := congrArg (fun D : (Fin 3 → ℝ) →L[ℝ] ℝ => D (T v)) zero
    rw [scalarDerivative] at equal
    change (fderiv ℝ L (X a)) (T.symm (T v))=0 at equal
    simpa only [T.symm_apply_apply] using equal
  have scalarLeaf : ∀ᶠ w in 𝓝 b, L' ((T ∘ Y) w)=L' ((T ∘ X) a) := by
    simpa only [L',Function.comp_apply,T.symm_apply_apply] using leaf
  obtain ⟨f,A,B,k,an,zero,flat,ca,cb,ck,kn,equation,factor⟩ :=
    signed_graph_contact_drift_germ (hx.mono fun _ h => transformed X h)
      (hy.mono fun _ h => transformed Y h)
      (by rw [dx]; exact T.injective.comp ix) (congrArg T meet) tangent
      (by rw [dy]; exact minor) scalarAnalytic scalarNoncritical scalarLeaf
  refine ⟨f,A,B,k,an,zero,flat,ca,cb,ck,kn,equation,?_⟩
  simpa only [L',Function.comp_apply,T.symm_apply_apply] using factor

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tangent_minimal_signed_scalar_germ
