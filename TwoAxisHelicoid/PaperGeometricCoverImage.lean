import TwoAxisHelicoid.PaperGeometricCoverImmersion

/-! Pointwise descent and the complete spatial image of the original
given geometric covering map. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set

theorem paper_geometric_cover_descent {M:Set E3} {L:PeriodPair}
    (X:PuncturedPeriodTorus L ≃ₜ M) {Xg:ℂ → Fin 3 → ℝ}
    (cover:∀ z,∀ hz:z∉L.lattice,
      WithLp.ofLp (X ⟨periodTorusProjection L z,fun h=>hz ((periodTorusProjection_eq_zero L z).mp h)⟩:E3)=Xg z)
    (hX:TwoAxisHarmonicConformalImmersion L Xg) (q:PuncturedPeriodTorus L) :
    harmonicTorusImmersion hX q=WithLp.ofLp (X q:E3) := by
  obtain ⟨z,hz⟩:=Quotient.exists_rep q.1
  have hp:periodTorusProjection L z=q.1:=hz
  have off:z∉L.lattice:=fun h=>q.2 (hp.symm.trans ((periodTorusProjection_eq_zero L z).mpr h))
  have qp:q=⟨periodTorusProjection L z,fun h=>off ((periodTorusProjection_eq_zero L z).mp h)⟩:=Subtype.ext hp.symm
  rw [qp,harmonicTorusImmersion_projection hX off,← cover z off]

theorem paper_geometric_cover_image {M:Set E3} {L:PeriodPair}
    (X:PuncturedPeriodTorus L ≃ₜ M) {Xg:ℂ → Fin 3 → ℝ}
    (cover:∀ z,∀ hz:z∉L.lattice,
      WithLp.ofLp (X ⟨periodTorusProjection L z,fun h=>hz ((periodTorusProjection_eq_zero L z).mp h)⟩:E3)=Xg z)
    (hX:TwoAxisHarmonicConformalImmersion L Xg) :
    range (coordinateToEuclidean ∘ harmonicTorusImmersion hX)=M := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    change coordinateToEuclidean (harmonicTorusImmersion hX q)∈M
    rw [paper_geometric_cover_descent X cover hX]
    exact (X q).property
  · intro hx
    refine ⟨X.symm ⟨x,hx⟩,?_⟩
    change coordinateToEuclidean (harmonicTorusImmersion hX (X.symm ⟨x,hx⟩))=x
    rw [paper_geometric_cover_descent X cover hX,X.apply_symm_apply]
    rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_geometric_cover_image
