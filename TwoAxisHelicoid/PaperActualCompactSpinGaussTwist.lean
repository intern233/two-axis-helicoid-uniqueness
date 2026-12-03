import TwoAxisHelicoid.PaperNonzeroTangentSpinCharacter
import TwoAxisHelicoid.PaperGeneralSurfaceSpinTorsor
import TwoAxisHelicoid.PaperCompactSurfaceSingularH1Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! On every Riemann surface the obstruction to descending curve winding to homology, and the correction for addition of classes, are independent of the chosen spin square. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
set_option maxHeartbeats 1200000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E F G : Y → Type*)
variable [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
variable [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
variable [∀ b,TopologicalSpace (G b)] [∀ b,AddCommGroup (G b)] [∀ b,Module ℂ (G b)]
  [∀ b,Module ℝ (G b)] [∀ b,IsScalarTower ℝ ℂ (G b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ G)] [FiberBundle ℂ G] [VectorBundle ℂ ℂ G]
  [VectorBundle ℝ ℂ G] [ContMDiffVectorBundle ∞ ℂ G 𝓘(ℝ,ℂ)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y:=Y)) (hν : IsSurfaceSpinSquare F ν)
    (ξ : Bundle.TotalSpace ℂ G → SurfaceCotangentTotal (Y:=Y)) (hξ : IsSurfaceSpinSquare G ξ)

/-- For homologous actual regular curves the discrepancy between their winding values
is independent of every smooth spin line and of any holomorphic structure. -/
theorem homologous_curve_winding_discrepancy_independent_of_spin (u v : RegularSpinCurve Y)
    (h : geometricCircleHomologyClass u.map=geometricCircleHomologyClass v.map) :
    u.spinValue F ν hν-v.spinValue F ν hν=u.spinValue E μ hμ-v.spinValue E μ hμ := by
  have a := surfaceCurveSpinValue_add_difference E F μ ν hμ hν u.map u.smooth u.regular
  have b := surfaceCurveSpinValue_add_difference E F μ ν hμ hν v.map v.smooth v.regular
  change u.spinValue F ν hν=u.spinValue E μ hμ+_ at a
  change v.spinValue F ν hν=v.spinValue E μ hμ+_ at b
  rw [a,b,h]
  abel

/-- For any three actual regular curves representing a homology sum, the correction in
the quadratic addition law has exactly the same value for every smooth spin square. -/
theorem winding_addition_correction_independent_of_spin (u v w : RegularSpinCurve Y)
    (h : geometricCircleHomologyClass w.map=geometricCircleHomologyClass u.map+geometricCircleHomologyClass v.map) :
    w.spinValue F ν hν-u.spinValue F ν hν-v.spinValue F ν hν=
      w.spinValue E μ hμ-u.spinValue E μ hμ-v.spinValue E μ hμ := by
  have a := surfaceCurveSpinValue_add_difference E F μ ν hμ hν u.map u.smooth u.regular
  have b := surfaceCurveSpinValue_add_difference E F μ ν hμ hν v.map v.smooth v.regular
  have d := surfaceCurveSpinValue_add_difference E F μ ν hμ hν w.map w.smooth w.regular
  change u.spinValue F ν hν=u.spinValue E μ hμ+_ at a
  change v.spinValue F ν hν=v.spinValue E μ hμ+_ at b
  change w.spinValue F ν hν=w.spinValue E μ hμ+_ at d
  rw [a,b,d,h,map_add]
  abel

/-- If the winding construction descends to an intersection refinement for one spin line,
the genuine Hom-line double-cover class constructs it for every other spin line. -/
theorem actual_reference_quadratic_transports_to_all_spins
    (q : geometricSingularH1 Y→ZMod 2) (I : geometricSingularH1 Y→geometricSingularH1 Y→ZMod 2)
    (quadratic : ∀ c d,q (c+d)=q c+q d+I c d)
    (hmatches : ∀ k : RegularSpinCurve Y,Topology.IsEmbedding k.map →
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>k.map (t:OrientationCircle)) →
      q (geometricCircleHomologyClass k.map)=k.spinValue E μ hμ) :
    let qF := fun c=>q c+surfaceSpinDifferenceH1 E F μ ν hμ hν c
    (∀ c d,qF (c+d)=qF c+qF d+I c d) ∧
    (∀ k : RegularSpinCurve Y,Topology.IsEmbedding k.map →
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>k.map (t:OrientationCircle)) →
      qF (geometricCircleHomologyClass k.map)=k.spinValue F ν hν) := by
  intro qF
  constructor
  · intro c d
    dsimp only [qF]
    rw [quadratic,map_add]
    abel
  · intro k emb sm
    change q (geometricCircleHomologyClass k.map)+_=_
    rw [hmatches k emb sm]
    exact (surfaceCurveSpinValue_add_difference E F μ ν hμ hν k.map k.smooth k.regular).symm


omit [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (F b)] in
/-- A linear spin difference shifts the sign in the genuine finite singular-H₁ Gauss
sum by the original form evaluated on the unique intersection-dual class. This is
conditional only on the stated reference quadratic refinement and nondegeneracy. -/
theorem actual_spin_difference_normalized_gauss_sum
    [PathConnectedSpace Y] [T2Space Y] [CompactSpace Y] (q : geometricSingularH1 Y→ZMod 2)
    (B : geometricSingularH1 Y→ₗ[ZMod 2] Module.Dual (ZMod 2) (geometricSingularH1 Y))
    (injective : Function.Injective B) (polar : ∀ x y,q (x+y)=q x+q y+B x y) :
    ∃! t : geometricSingularH1 Y,
      (∀ x,B t x=surfaceSpinDifferenceH1 E F μ ν hμ hν x) ∧
      compactSingularH1NormalizedGaussSum (fun x=>q x+surfaceSpinDifferenceH1 E F μ ν hμ hν x)=
        quadraticModTwoSign (q t)*compactSingularH1NormalizedGaussSum q := by
  classical
  have _ := compact_riemann_surface_singular_H1_finite (X:=Y)
  let _ : Fintype (geometricSingularH1 Y) := Fintype.ofFinite _
  let δ : Module.Dual (ZMod 2) (geometricSingularH1 Y) := (surfaceSpinDifferenceH1 E F μ ν hμ hν).hom
  have surj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp injective
  obtain ⟨t,rep⟩ := surj δ
  have ev (x : geometricSingularH1 Y) : B t x=surfaceSpinDifferenceH1 E F μ ν hμ hν x :=
    DFunLike.congr_fun rep x
  refine ⟨t,⟨ev,?_⟩,?_⟩
  · have point (x : geometricSingularH1 Y) :
        quadraticModTwoSign (q x+surfaceSpinDifferenceH1 E F μ ν hμ hν x)=
          quadraticModTwoSign (q t)*quadraticModTwoSign (q (t+x)) := by
      rw [←ev,polar,quadraticModTwoSign_add (q t+q x),quadraticModTwoSign_add (q t) (q x),
        quadraticModTwoSign_add (q x) (B t x)]
      have h := quadraticModTwoSign_sq (q t)
      linear_combination -(quadraticModTwoSign (q x)*quadraticModTwoSign (B t x))*h
    change (Real.sqrt (Fintype.card (geometricSingularH1 Y)))⁻¹ *
        (∑ x,quadraticModTwoSign (q x+surfaceSpinDifferenceH1 E F μ ν hμ hν x))=_
    simp_rw [point]
    have hsum : (∑ i : geometricSingularH1 Y, quadraticModTwoSign (q (t + i))) = ∑ i, quadraticModTwoSign (q i) :=
      Equiv.sum_comp (Equiv.addLeft t) (fun x => quadraticModTwoSign (q x))
    rw [←Finset.mul_sum, hsum]
    change _=quadraticModTwoSign (q t)*((Real.sqrt (Fintype.card (geometricSingularH1 Y)))⁻¹ *
      (∑ x,quadraticModTwoSign (q x)))
    ring
  · intro a ha
    apply injective
    ext x
    exact (ha.1 x).trans (ev x).symm
end TwoAxisHelicoid.Paper
