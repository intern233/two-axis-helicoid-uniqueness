import TwoAxisHelicoid.PaperPuncturedDoubleCoverClassification
import TwoAxisHelicoid.PaperPuncturedMultiplierBundle

/-! Every actual quadratic complex line on the punctured torus is
isomorphic to the restriction of an actual compact multiplier spin line.
The two-sheeted root cover, its monodromy and its model are conclusions. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology
set_option maxHeartbeats 2000000
variable (L : PeriodPair) (E : PuncturedPeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

variable (P : Bundle.TotalSpace ℂ E → ℂ) (hP : Continuous P)
  (hPhom : ∀ (b : PuncturedPeriodTorus L) (a : ℂ) (v : E b),P ⟨b,a • v⟩=a^2*P ⟨b,v⟩)
  (hPsurj : ∀ b,Function.Surjective (fun v : E b => P ⟨b,v⟩))

include hP hPhom hPsurj in
theorem punctured_quadratic_line_root_classification :
    ∃ χ : L.lattice →+ ZMod 2,∃ H : PuncturedSignCover L χ ≃ₜ QuadraticLineRoots E P,
      (∀ r,(H r).1.1=puncturedSignCoverProjection L χ r) ∧
      ∀ r,H (puncturedSignDeck L χ r)=quadraticLineRootDeck E P hPhom (H r) := by
  obtain ⟨v,hv⟩ := hPsurj (puncturedTorusCenter L) 1
  let e₀ : QuadraticLineRoots E P := ⟨⟨puncturedTorusCenter L,v⟩,hv⟩
  exact punctured_torus_double_cover_classification L (quadraticLineRootProjection E P)
    (quadraticLineRootProjection_isCoveringMap E P hP hPhom hPsurj)
    (quadraticLineRootDeck E P hPhom) (quadraticLineRootNeg_involutive E P hPhom)
    (quadraticLineRootDeck_free E P hPhom) (quadraticLineRootProjection_fibers E P hPhom hPsurj)
    e₀ rfl

include hP hPhom hPsurj in
theorem punctured_quadratic_line_model_exists :
    ∃ χ : L.lattice →+ ZMod 2,
      ∃ G : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) ≃ₜ Bundle.TotalSpace ℂ E,
        (∀ b,∃ g : PuncturedMultiplierFiber L χ b ≃ₗ[ℂ] E b,∀ v,G ⟨b,v⟩=⟨b,g v⟩) ∧
        ∀ v,P (G v)=puncturedMultiplierCoefficient L χ v := by
  obtain ⟨χ,H,hb,hd⟩ := punctured_quadratic_line_root_classification L E P hP hPhom hPsurj
  let M := PuncturedMultiplierFiber L χ
  let Q := puncturedMultiplierCoefficient L χ
  let H₀ := puncturedMultiplierRootHomeomorph L χ
  let K : QuadraticLineRoots M Q ≃ₜ QuadraticLineRoots E P := H₀.symm.trans H
  have hKbase (r : QuadraticLineRoots M Q) : (K r).1.1=r.1.1 := by
    have h₁ := hb (H₀.symm r)
    have h₂ := puncturedMultiplierRootHomeomorph_base L χ (H₀.symm r)
    have h₃ := congrArg (fun u : QuadraticLineRoots M Q => u.1.1) (H₀.apply_symm_apply r)
    exact h₁.trans (h₂.symm.trans h₃)
  have hKdeck (r : QuadraticLineRoots M Q) :
      K (quadraticLineRootDeck M Q (puncturedMultiplierCoefficient_homogeneous L χ) r)=
        quadraticLineRootDeck E P hPhom (K r) := by
    have hi : H₀.symm (quadraticLineRootDeck M Q (puncturedMultiplierCoefficient_homogeneous L χ) r)=
        puncturedSignDeck L χ (H₀.symm r) := by
      apply H₀.injective
      rw [H₀.apply_symm_apply,puncturedMultiplierRootHomeomorph_deck,H₀.apply_symm_apply]
    change H (H₀.symm (quadraticLineRootDeck M Q (puncturedMultiplierCoefficient_homogeneous L χ) r))=_
    rw [hi,hd]
    rfl
  obtain ⟨G,hGlin,hGsq,_⟩ := quadratic_root_homeomorph_extends_linearly M E Q P
    (puncturedMultiplierCoefficient_homogeneous L χ) hPhom
    (puncturedMultiplierCoefficient_surjective L χ) K hKbase hKdeck
    (puncturedMultiplierCoefficient_continuous L χ) hP hPsurj
  exact ⟨χ,G,hGlin,hGsq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_quadratic_line_root_classification
#print axioms TwoAxisHelicoid.Paper.punctured_quadratic_line_model_exists
