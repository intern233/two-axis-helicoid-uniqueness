import TwoAxisHelicoid.PaperSpinOpenCompactAmbient
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology TopologicalSpace Bundle CategoryTheory
open scoped Topology Manifold ContDiff BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

variable {Z:Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (F:Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z) (E : Z → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
     (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Z)) (sq:IsSurfaceSpinSquare E μ)

omit [T2Space Z] in
theorem spin_refinement_biholo_all_classes (P:geometricSingularH1 Y→ZMod 2) (Q:geometricSingularH1 Z→ZMod 2)
    (p:representsActualEmbeddedSpin _ _ (paper_definition_8_1_part_2 F E μ sq) P)
    (q:representsActualEmbeddedSpin E μ sq Q) (x:geometricSingularH1 Y):
    P x=Q (geometricHomeomorphSingularH1Equiv F.toHomeomorph x) :=by
  let tq:=paper_definition_8_1_part_2 F E μ sq
  obtain ⟨J,inst,u,apart,eq⟩:=every_class_is_disjoint_embedded_sum_all_components _ _ tq x
  let v (j:J):C(OrientationCircle,Z):=(⟨F,F.continuous⟩:C(Y,Z)).comp (u j).curve.map
  have fs:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F:=by
    intro y
    obtain ⟨hc,hd⟩:=contMDiffAt_iff.mp (F.contMDiff y)
    exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le (by simp)⟩
  choose cs reg val using fun j=>paper_lemma_8_2_part_5_general_surface_curve F E μ sq (u j).curve.map (u j).curve.smooth (u j).curve.regular
  let w (j:J):SpinEmbeddedCircle Z:=⟨⟨v j,cs j,reg j⟩,fs.comp (u j).smooth,F.injective.comp (u j).injective⟩
  have wa:spinEmbeddedFamilyApart w:=by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,e⟩
    exact Set.disjoint_left.mp (apart ne) (mem_range_self s) ⟨t,F.injective e⟩
  have hom:geometricHomeomorphSingularH1Equiv F.toHomeomorph (spinEmbeddedTotalH1 u)=spinEmbeddedTotalH1 w:=by
    unfold spinEmbeddedTotalH1
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _=>geometricCircleHomologyClass_map _ (u j).curve.map)
  rw [←eq,p J u apart,hom,q J w wa]
  exact Finset.sum_congr rfl (fun j _=>val j)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_refinement_biholo_all_classes
