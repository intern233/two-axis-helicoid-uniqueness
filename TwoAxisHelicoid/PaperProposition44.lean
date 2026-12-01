import TwoAxisHelicoid.PaperGraphPitchNormalization
import TwoAxisHelicoid.PaperGaussianFrame

/-!
# Proposition 4.4 of the final paper, with its unrestricted geometric scope

This proposition applies to an arbitrary properly embedded minimal surface with
exactly one end and bounded Gaussian curvature.  There is no genus bound, no
line hypothesis, and no conformal compactification hypothesis.  The helicoid may
have either pitch sign and any Euclidean position or orientation.

`HasExactlyOneEnd` is defined by a standard compact exhaustion with nonempty
connected complements. `PaperOneEndTopology` proves its equivalence with the
cofinal connected-tail formulation used in the underlying geometric proof.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A properly embedded minimal surface with its actual position map.  In
contrast to `PaperSurface`, this structure has no specified topological type. -/
structure ProperMinimalSurface where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [separation : T2Space carrier]
  [charts : ChartedSpace ℂ carrier]
  [manifold : IsManifold 𝓘(ℝ,ℂ) ∞ carrier]
  position : carrier → Fin 3 → ℝ
  closedEmbedding : IsClosedEmbedding position
  smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ position
  immersion : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) position q)
  minimal : ∀ q, coordinateMeanCurvature (position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0

attribute [instance] ProperMinimalSurface.topology ProperMinimalSurface.separation
  ProperMinimalSurface.charts ProperMinimalSurface.manifold

def ProperMinimalSurface.image (s : ProperMinimalSurface) : Set E3 :=
  range (coordinateToEuclidean ∘ s.position)

/-- Boundedness of the actual Gaussian curvature of the actual immersion. -/
def ProperMinimalSurface.HasBoundedGaussianCurvature (s : ProperMinimalSurface) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q,
    |chartGaussianCurvature (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)| ≤ C

/-- The general placement step.  The slightly stronger conclusion allows
Gaussian curvature to be bounded only off a compact set. -/
theorem graph_end_of_one_end_bounded_curvature {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (X : M → Fin 3 → ℝ) (cl : IsClosedEmbedding X)
    (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X)
    (di : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (one : HasExactlyOneEnd M)
    {K : Set M} (kc : IsCompact K) {C : ℝ} (nonneg : 0 ≤ C)
    (bound : ∀ q ∉ K, |chartGaussianCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)| ≤ C)
    {H : Set E3} (hH : IsHelicoid H)
    (pos : DistTendsToZero (range (coordinateToEuclidean ∘ X)) H) :
    HasC1GraphEnd (range (coordinateToEuclidean ∘ X)) H := by
  classical
  obtain ⟨Z, U, p, hp, rfl, -⟩ := hH
  obtain ⟨F, hF⟩ := frame_of_isometry U
  let f := F.homeo
  let Y := f ∘ X
  have fs : ContMDiff 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ) ∞ f :=
    contMDiff_const.add F.linear.toContinuousLinearMap.contMDiff
  have fd (y : Fin 3 → ℝ) : fderiv ℝ f y = F.linear.toContinuousLinearMap := by
    change fderiv ℝ (fun v : Fin 3 → ℝ => F.offset + F.linear v) y = _
    rw [fderiv_const_add]
    exact F.linear.toContinuousLinearMap.hasFDerivAt.fderiv
  have iy (q : M) : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Y q) := by
    change Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) (f ∘ X) q)
    rw [mfderiv_comp q (fs.mdifferentiable (by simp) _) (sm.mdifferentiable (by simp) _),
      mfderiv_eq_fderiv, fd]
    exact F.linear.injective.comp (di q)
  have my (q : M) :
      coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 :=
    coordinate_minimal_orthogonal_affine F.linear F.orthogonal F.offset (minimal q)
  have bycurv (q : M) (hq : q ∉ K) :
      |chartGaussianCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)| ≤ C := by
    change |chartGaussianCurvature
      (fun w => F.offset + F.linear (X ((chartAt ℂ q).symm w))) ((chartAt ℂ q) q)| ≤ C
    rw [chartGaussianCurvature_orthogonal_affine F.linear F.orthogonal F.offset]
    exact bound q hq
  have himage : range (coordinateToEuclidean ∘ Y) =
      U.symm '' range (coordinateToEuclidean ∘ X) := by
    rw [← range_comp]
    apply congrArg range
    funext q
    exact hF (X q)
  have cancel (A : Set E3) : U '' (U.symm '' A) = A := by
    rw [image_image]
    simp
  have cancel' (A : Set E3) : U.symm '' (U '' A) = A := by
    rw [image_image]
    simp
  have py : DistTendsToZero (range (coordinateToEuclidean ∘ Y)) (helicoidSurface p) := by
    have h := dist_isometry_image U (M := U.symm '' range (coordinateToEuclidean ∘ X))
      (H := U '' helicoidSurface p) (by rw [cancel]; exact pos)
    rwa [cancel', ← himage] at h
  have hg := proposition_4_4_standard Y (f.isClosedEmbedding.comp cl) (fs.comp sm) iy my
    one kc nonneg bycurv hp py
  have h := graphEnd_isometry U hg
  rwa [himage, cancel] at h

/-- Exact scope of final-paper Proposition 4.4 (`prop:graph-end`). -/
def Proposition44 : Prop :=
  ∀ s : ProperMinimalSurface, HasExactlyOneEnd s.carrier → s.HasBoundedGaussianCurvature →
    ∀ H : Set E3, IsHelicoid H → DistTendsToZero s.image H → HasC1GraphEnd s.image H

/-- Final-paper Proposition 4.4, with its full genus-free and axis-free scope. -/
theorem proposition_4_4 : Proposition44 := by
  intro s one bound H hH pos
  obtain ⟨C, hC, hc⟩ := bound
  exact graph_end_of_one_end_bounded_curvature s.position s.closedEmbedding s.smooth s.immersion
    s.minimal one isCompact_empty hC (fun q _ => hc q) hH pos

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.graph_end_of_one_end_bounded_curvature
#print axioms TwoAxisHelicoid.Paper.proposition_4_4
