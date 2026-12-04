import TwoAxisHelicoid.PaperIntrinsicLiftTangent
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff

/-- Every spatially smooth disk lying in one regular leaf has physical
differential tangent to that leaf. Its lift need not be assumed continuous
in the generally finer intrinsic topology. -/
theorem raw_regular_leaf_disk_tangent
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (reg : x ∈ L \ S) (X : ℂ → Fin 3 → ℝ) {U : Set ℂ}
    (ou : IsOpen U) (sm : ∀ z ∈ U, ContDiffAt ℝ ∞ X z)
    (leaf : ∀ z ∈ U, coordinateToEuclidean (X z) ∈ A.leaf x) {z : ℂ} (hz : z ∈ U) :
    (fderiv ℝ X z).range ≤ A.tangentPlane (coordinateToEuclidean (X z)) := by
  classical
  let _ := A.intrinsicLeafTopology reg
  let _ : SigmaCompactSpace (IntrinsicBlowdownLeaf A x) := (A.intrinsicLeaf_countability reg).1
  let _ : BaireSpace U := ou.baireSpace
  let f := fun w : ℂ => (if h : w ∈ U then ⟨coordinateToEuclidean (X w),leaf w h⟩
    else ⟨x,A.mem_leaf_self x⟩ : IntrinsicBlowdownLeaf A x)
  have eqp (w) (hw : w ∈ U) : (f w).position=coordinateToEuclidean (X w) := by simp [f,hw]
  let Z := fun w : U => coordinateToEuclidean (X w)
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun w =>
    (coordinateToEuclidean.continuous.continuousAt.comp (sm w w.property).continuousAt).comp continuous_subtype_val.continuousAt
  have phys : Continuous (IntrinsicBlowdownLeaf.position ∘ (U.domRestrict f)) := by
    convert cz using 1
    funext w
    exact eqp w w.property
  obtain ⟨V,_,dense,continuousLift⟩ := intrinsic_lift_continuous_on_dense_open
    (A.intrinsicLeaf_position_continuous reg) (fun _ _ e => IntrinsicBlowdownLeaf.ext e) _ phys
  have regZ (w:U) : Z w ∈ L \ S := A.leaf_subset_regular reg (leaf w w.property)
  have normals : Continuous (A.normalProjection ∘ Z) :=
    (raw_normal_projection_continuous_on_regular_limit finer A regular).comp_continuous cz regZ
  rintro _ ⟨v,rfl⟩
  let B := fun w : U => coordinateToEuclidean (fderiv ℝ X w v)
  let H := fun w : U => A.normalProjection (Z w) (B w)
  have cb : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (coordinateToEuclidean.continuous.continuousAt.comp
      (((sm w w.property).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)).comp
        continuous_subtype_val.continuousAt
  have ch : Continuous H := normals.clm_apply cb
  have zero : V ⊆ {w : U | H w=0} := by
    intro w hw
    have cfw := ((continuousWithinAt_iff_continuousAt_domRestrict f w.property).mpr
      (continuousLift w hw)).continuousAt (ou.mem_nhds w.property)
    have ev : ∀ᶠ y in 𝓝 (w:ℂ),coordinateToEuclidean (X y)=(f y).position := by
      filter_upwards [ou.mem_nhds w.property] with y hy
      exact (eqp y hy).symm
    have tan := A.tangent_of_continuous_intrinsic_lift reg f X (sm w w.property) ev cfw
    rw [eqp w w.property] at tan
    apply (A.mem_tangentPlane_iff_normalProjection_zero (regZ w) _).mp
    exact tan ⟨v,rfl⟩
  apply (A.mem_tangentPlane_iff_normalProjection_zero (regZ ⟨z,hz⟩) _).mpr
  exact closure_minimal zero (isClosed_eq ch continuous_const) (dense ⟨z,hz⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_regular_leaf_disk_tangent
