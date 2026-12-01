import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compactifying actual embedded straight lines

These are purely topological consequences of a proper embedded surface and an
actual complete line in its image. No conformal filling or end behavior occurs.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Metric Function Filter
open scoped OnePoint

/-- A closed embedding extends to an embedding of one-point compactifications.
Both endpoints of a proper line therefore meet only at the actual added point. -/
theorem closed_embedding_onePoint_map {M E : Type*}
    [TopologicalSpace M] [T2Space M] [TopologicalSpace E]
    [T2Space E] [LocallyCompactSpace E] {f : M → E}
    (embedded : IsClosedEmbedding f) : IsEmbedding (OnePoint.map f) := by
  have continuous : Continuous (OnePoint.map f) := OnePoint.continuous_map embedded.continuous
    (by simpa only [coclosedCompact_eq_cocompact] using embedded.tendsto_cocompact)
  have injective : Injective (OnePoint.map f) := by
    intro a b eq
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec <;> simp_all
    | coe a =>
      induction b using OnePoint.rec with
      | infty => simp_all
      | coe b =>
        have : f a=f b := OnePoint.coe_eq_coe.mp eq
        exact congrArg (OnePoint.some : M → OnePoint M) (embedded.injective this)
  exact (continuous.isClosedEmbedding injective).isEmbedding

/-- The ambient line has a unique, proper intrinsic parametrization on an
embedded surface. Properness follows from the actual straight-line map. -/
theorem embedded_straight_line_parameter {M E : Type*}
    [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : M → E} (embedded : IsEmbedding X) (P V : E) (vne : V ≠ 0)
    (line : ∀ t : ℝ, P+t • V ∈ range X) :
    ∃ γ : ℝ → M, IsClosedEmbedding γ ∧ ∀ t, X (γ t)=P+t • V := by
  let γ : ℝ → M := fun t => embedded.toHomeomorph.symm ⟨P+t • V,line t⟩
  have eq (t : ℝ) : X (γ t)=P+t • V :=
    congrArg Subtype.val (embedded.toHomeomorph.apply_symm_apply ⟨P+t • V,line t⟩)
  have closed : IsClosedEmbedding (X ∘ γ) := by
    have h := (Homeomorph.addLeft P).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (𝕜 := ℝ) vne)
    convert h using 1
    funext t
    exact eq t
  exact ⟨γ,IsClosedEmbedding.of_comp embedded closed,eq⟩

/-- An actual proper straight line compactifies to an embedded circle in the
actual one-point compactification. Its distinguished circle point is exactly
the added point of the surface. -/
theorem embedded_straight_line_compact_circle {M E : Type*}
    [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : M → E} (embedded : IsEmbedding X) (P V : E) (vne : V ≠ 0)
    (line : ∀ t : ℝ, P+t • V ∈ range X) :
    ∃ γ : ℝ → M, IsClosedEmbedding γ ∧ (∀ t, X (γ t)=P+t • V) ∧
      IsEmbedding (OnePoint.map γ) ∧
      ∃ J : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → OnePoint M,
        IsEmbedding J ∧ range J=range (OnePoint.map γ) ∧
        ∃ z, J z=∞ ∧ ∀ w, J w=∞ → w=z := by
  obtain ⟨γ,closed,eq⟩ := embedded_straight_line_parameter embedded P V vne line
  have circle := closed_embedding_onePoint_map closed
  let H : OnePoint ℝ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  let J := OnePoint.map γ ∘ H.symm
  have ej : IsEmbedding J := circle.comp H.symm.isEmbedding
  refine ⟨γ,closed,eq,circle,J,ej,?_,H ∞,?_,?_⟩
  · exact H.symm.surjective.range_comp _
  · simp [J]
  · intro w hw
    apply ej.injective
    simpa [J] using hw

/-- If an actual ambient reflection fixes exactly the line, its induced
surface involution fixes exactly the compactified intrinsic line, including
the point at infinity. No smooth structure at that point is assumed. -/
theorem compactified_line_fixed_locus {M E : Type*}
    [TopologicalSpace M] [TopologicalSpace E]
    {X : M → E} (embedded : IsEmbedding X) (γ : ℝ → M)
    (axis : ℝ → E) (eq : ∀ t, X (γ t)=axis t)
    (R : E → E) (fixed : ∀ x, R x=x ↔ x∈range axis)
    (f : M ≃ₜ M) (move : ∀ p, X (f p)=R (X p)) :
    {p : OnePoint M | f.onePointCongr p=p}=range (OnePoint.map γ) := by
  ext p
  induction p using OnePoint.rec with
  | infty => exact ⟨fun _ => ⟨∞,rfl⟩,fun _ => rfl⟩
  | coe p =>
    constructor
    · intro h
      have hp : f p=p := OnePoint.coe_eq_coe.mp h
      have ambient : R (X p)=X p := (move p).symm.trans (congrArg X hp)
      obtain ⟨t,ht⟩ := (fixed _).mp ambient
      have equal : γ t=p := embedded.injective ((eq t).trans ht)
      exact ⟨(t : OnePoint ℝ),congrArg (OnePoint.some : M → OnePoint M) equal⟩
    · rintro ⟨t,ht⟩
      induction t using OnePoint.rec with
      | infty => simp at ht
      | coe t =>
        have equal : γ t=p := OnePoint.coe_eq_coe.mp ht
        have member : X p∈range axis := ⟨t,by rw [← equal,eq]⟩
        have hp : f p=p := embedded.injective ((move p).trans ((fixed _).mpr member))
        exact congrArg (OnePoint.some : M → OnePoint M) hp

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.closed_embedding_onePoint_map
#print axioms TwoAxisHelicoid.embedded_straight_line_compact_circle
#print axioms TwoAxisHelicoid.compactified_line_fixed_locus
