import TwoAxisHelicoid.PaperActualLeafRadialMetric
import TwoAxisHelicoid.PaperTransverseRegularNormalProjection
import TwoAxisHelicoid.PaperIntrinsicLiftDenseContinuity
import TwoAxisHelicoid.SmoothImmersionLeftInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff

/-- An intrinsically continuous lift of a spatially smooth disk has
derivative in the actual regular plane of the raw blowdown atlas. -/
theorem BlowdownRegularAtlas.tangent_of_continuous_intrinsic_lift
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (reg : x ∈ L \ S)
    (f : ℂ → IntrinsicBlowdownLeaf A x) {z : ℂ}
    (X : ℂ → Fin 3 → ℝ) (sm : ContDiffAt ℝ ∞ X z)
    (sp : ∀ᶠ w in 𝓝 z, coordinateToEuclidean (X w)=(f w).position)
    (cf : letI := A.intrinsicLeafTopology reg; ContinuousAt f z) :
    (fderiv ℝ X z).range ≤ A.tangentPlane (f z).position := by
  let _ := A.intrinsicLeafTopology reg
  let p := f z
  let P := A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)
  obtain ⟨e,r,rp,rs,dom,ec,tar,model⟩ := A.intrinsicLeaf_chart_at reg p
  let k := e ∘ f
  have ck : ContinuousAt k z := (e.continuousAt dom).comp cf
  have at0 : k z=0 := ec
  have inside : k z ∈ ball (0:ℂ) (1/4096) := by rw [at0];exact mem_ball_self (by norm_num)
  have germ : P.position ∘ k =ᶠ[𝓝 z] X := by
    filter_upwards [sp,cf.eventually (e.open_source.mem_nhds dom)] with w hw hdom
    have pos := model (k w) (tar ▸ e.map_source hdom)
    rw [show e.symm (k w)=f w from e.left_inv hdom] at pos
    exact surfaceCartesianEquiv.symm.injective (pos.symm.trans hw.symm)
  have ks := contDiffAt_of_comp_immersion (P.analytic _ inside).contDiffAt (P.regular _ inside)
    ck (sm.congr_of_eventuallyEq germ)
  have fd := ((P.analytic _ inside).differentiableAt.hasFDerivAt.comp z
    (ks.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [←germ.fderiv_eq,fd]
  change _ ≤ A.tangentPlane p.position
  rw [← A.tangentPlane_eq_of_patch (A.leaf_subset_regular reg p.mem_leaf) P inside
    (at0 ▸ P.center)]
  rintro _ ⟨v,rfl⟩
  exact ⟨fderiv ℝ k z v,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.tangent_of_continuous_intrinsic_lift
