import TwoAxisHelicoid.PaperSmoothCapCompact
import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.CompactPunctureHomeomorphism

/-! A compact cap of an actual punctured torus embedding. The assertion
retains image equality on every prescribed compact ambient set and the
pointwise identity. The finite points are those of the original surface. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000

def HasSmoothCompactCaps {L : PeriodPair} (X : PuncturedPeriodTorus L → E3) : Prop :=
  ∀ K : Set E3,IsCompact K →
    ∃ (F : PeriodTorus L → E3) (cs : ChartedSpace (ℝ×ℝ) (PeriodTorus L)),letI:=cs
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ (PeriodTorus L) ∧ IsClosedEmbedding F ∧
      ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) ∞ F ∧
      (∀ x,Function.Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E3) F x)) ∧
      (range F ∩ K=range X ∩ K) ∧ (∀ q,X q∈K → F q.1=X q) ∧ F 0∉K

theorem HasSmoothCompactCaps.ambient {L : PeriodPair} {X : PuncturedPeriodTorus L → E3}
    (h : HasSmoothCompactCaps X) (A : E3 ≃ₜ E3)
    (hA : ContDiff ℝ ∞ A) (hAi : ContDiff ℝ ∞ A.symm) :
    HasSmoothCompactCaps (A ∘ X) := by
  intro K hK
  obtain ⟨G,cs,hm,he,hs,hi,hKG,hfix,hp⟩ := h (A.symm '' K) (hK.image A.symm.continuous)
  let _ := cs
  let _ := hm
  let F := A ∘ G
  have hpre (y : E3) : y∈A.symm '' K ↔ A y∈K := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [A.apply_symm_apply] using hz
    · intro hy
      exact ⟨A y,hy,A.symm_apply_apply y⟩
  have hfixF (q : PuncturedPeriodTorus L) (hq : (A ∘ X) q∈K) : F q.1=(A ∘ X) q := by
    exact congrArg A (hfix q ((hpre _).mpr hq))
  refine ⟨F,cs,hm,A.isClosedEmbedding.comp he,hA.contMDiff.comp hs,?_,?_,hfixF,?_⟩
  · intro x
    rw [mfderiv_comp x (hA.contMDiff.mdifferentiable (by simp) _)
      (hs.mdifferentiable (by simp) x),mfderiv_eq_fderiv]
    exact (smooth_homeomorph_fderiv_injective A hA hAi _).comp (hi x)
  · ext y
    constructor
    · rintro ⟨⟨q,rfl⟩,hq⟩
      have hmem := (Set.ext_iff.mp hKG (G q)).mp ⟨mem_range_self q,(hpre _).mpr hq⟩
      obtain ⟨u,hu⟩ := hmem.1
      exact ⟨⟨u,congrArg A hu⟩,hq⟩
    · rintro ⟨⟨q,rfl⟩,hq⟩
      exact ⟨⟨q.1,hfixF q hq⟩,hq⟩
  · intro hq
    exact hp ((hpre _).mpr hq)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasSmoothCompactCaps.ambient
