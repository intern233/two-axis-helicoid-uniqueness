import TwoAxisHelicoid.PaperSpinAllSurfacesQuadratic
import TwoAxisHelicoid.PaperUniqueGeometricIntersectionForm
import TwoAxisHelicoid.PaperSmoothClosedSpinField

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology TopologicalSpace Bundle CategoryTheory
open scoped Topology Manifold ContDiff BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- The quadratic form of the spin structure, evaluated on actual singular
homology. The closed descent theorem supplies existence and uniqueness. -/
def surfaceSpinHomologyQuadratic : geometricSingularH1 Y → ZMod 2 :=
  (spin_unique_quadratic_refinement_all_surfaces E μ sq).exists.choose

theorem surfaceSpinHomologyQuadratic_represents :
    representsActualEmbeddedSpin E μ sq (surfaceSpinHomologyQuadratic E μ sq) :=
  (spin_unique_quadratic_refinement_all_surfaces E μ sq).exists.choose_spec.1

theorem surfaceSpinHomologyQuadratic_on_circle (u : SpinEmbeddedCircle Y) :
    surfaceSpinHomologyQuadratic E μ sq u.homology = u.curve.spinValue E μ sq := by
  have ap : spinEmbeddedFamilyApart (fun _ : Unit => u) := fun _ _ ne => False.elim (ne (Subsingleton.elim ..))
  simpa [spinEmbeddedTotalH1,spinEmbeddedTotalValue] using
    surfaceSpinHomologyQuadratic_represents E μ sq Unit (fun _ => u) ap

/-- Definition 8.1(4), with an actual smooth positive lift and the tangent
winding evaluated on the homology class of the embedded curve. -/
theorem paper_definition_8_1_part_4_all_surfaces (u : SpinEmbeddedCircle Y) :
    (∃ V : C(OrientationCircle,TangentBundle 𝓘(ℂ) Y),
       (∀ z,(V z).1=u.curve.map z ∧ (show ℂ from (V z).2)≠0) ∧
       ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (fun t:ℝ => V (t:OrientationCircle)) ∧
       HasSurfaceSmoothClosedSpinLift μ u.curve.map V) ∧
    ∀ (V : C(OrientationCircle,TangentBundle 𝓘(ℂ) Y))
       (vb : ∀ z,(V z).1=u.curve.map z) (vn : ∀ z,(show ℂ from (V z).2)≠0),
       ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (fun t:ℝ => V (t:OrientationCircle)) →
       HasSurfaceSmoothClosedSpinLift μ u.curve.map V →
       let v := surfaceSpinCircleInterval V
       let hb : ∀ s:unitInterval,(v s).1=u.curve.map (s.1:OrientationCircle) := fun _ => vb _
       let hn : ∀ s:unitInterval,(show ℂ from (v s).2)≠0 := fun _ => vn _
       let hc : v 1=v 0 := by change V ((1:ℝ):OrientationCircle)=V ((0:ℝ):OrientationCircle); rw [AddCircle.coe_period,AddCircle.coe_zero]
       surfaceSpinHomologyQuadratic E μ sq u.homology =
         (circleLoopWinding (surfaceCurveTangentRatio _ u.curve.smooth u.curve.regular v hb hn)
           (surfaceCurveTangentRatio_closed _ u.curve.smooth u.curve.regular v hb hc hn) : ZMod 2)+1 := by
  constructor
  · obtain ⟨V,G,sv,sg,law⟩ := paper_definition_8_1_part_4_smooth_closed_lift E μ sq u.curve.map u.smooth u.curve.regular
    exact ⟨V,fun z => ⟨(law z).1,(law z).2.2.1⟩,sv,G,sg,fun z => ⟨(law z).2.1,1,zero_lt_one,(law z).2.2.2⟩⟩
  · intro V vb vn sv lift
    rw [surfaceSpinHomologyQuadratic_on_circle]
    exact paper_definition_8_1_part_4_smooth_winding E μ sq u.curve.map u.smooth u.curve.regular V vb vn sv lift

/-- Lemma 8.2(2), including the evaluation of the polar form by counting
the actual transverse intersections of a pair of embedded representatives. -/
theorem paper_lemma_8_2_part_2_all_surfaces :
    realizesSmoothSurfaceIntersection (spinSurfaceIntersection (spinAllSurfaceEmbeddedGenerators E μ sq)) ∧
    ∀ x y : geometricSingularH1 Y, surfaceSpinHomologyQuadratic E μ sq (x+y)=
        surfaceSpinHomologyQuadratic E μ sq x + surfaceSpinHomologyQuadratic E μ sq y +
          spinSurfaceIntersection (spinAllSurfaceEmbeddedGenerators E μ sq) x y :=
  ⟨spinSurfaceIntersection_evaluates _,(spin_unique_quadratic_refinement_all_surfaces E μ sq).exists.choose_spec.2⟩

theorem paper_lemma_8_2_part_3_all_surfaces (U : Opens Y) [ConnectedSpace U] (x : geometricSingularH1 U) :
    surfaceSpinHomologyQuadratic (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
      (openSubsetSpinSquare_isSurfaceSpinSquare U E μ sq) x =
    surfaceSpinHomologyQuadratic E μ sq (geometricSingularH1Map (openSubsetContinuousInclusion U) x) :=
  spin_refinement_restriction_all_classes E μ sq U _ _ (surfaceSpinHomologyQuadratic_represents _ _ _)
    (surfaceSpinHomologyQuadratic_represents _ _ _) x

variable (F : Y → Type*) [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
    [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    (ν : Bundle.TotalSpace ℂ F→SurfaceCotangentTotal (Y:=Y)) (tq : IsSurfaceSpinSquare F ν)

theorem surfaceSpinHomologyQuadratic_difference (x : geometricSingularH1 Y) :
    surfaceSpinHomologyQuadratic F ν tq x=surfaceSpinHomologyQuadratic E μ sq x + surfaceSpinDifferenceH1 E F μ ν sq tq x :=
  spin_refinement_difference_all_classes E F μ ν sq tq _ _ (surfaceSpinHomologyQuadratic_represents _ _ _)
    (surfaceSpinHomologyQuadratic_represents _ _ _) x

theorem paper_lemma_8_2_part_4_all_surfaces (iso : SurfaceSpinIsomorphic E F μ ν) :
    surfaceSpinHomologyQuadratic E μ sq = surfaceSpinHomologyQuadratic F ν tq := by
  funext x
  obtain ⟨J,_,u,ap,eq⟩ := every_class_is_disjoint_embedded_sum E μ sq x
  rw [← eq,surfaceSpinHomologyQuadratic_represents E μ sq J u ap,surfaceSpinHomologyQuadratic_represents F ν tq J u ap]
  exact Finset.sum_congr rfl (fun j _ => paper_lemma_8_2_part_4_general_surface_curve E F μ ν sq tq iso
    (u j).curve.map (u j).curve.smooth (u j).curve.regular)

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] [ConnectedSpace Z]

theorem paper_lemma_8_2_part_5_all_surfaces (f : Z ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Y) :
    surfaceSpinHomologyQuadratic _ _ (paper_definition_8_1_part_2 f E μ sq) =
      (surfaceSpinHomologyQuadratic E μ sq) ∘ (geometricHomeomorphSingularH1Equiv f.toHomeomorph) := by
  funext x
  exact spin_refinement_biholo_all_classes f E μ sq _ _ (surfaceSpinHomologyQuadratic_represents _ _ _)
    (surfaceSpinHomologyQuadratic_represents _ _ _) x

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_all_surfaces
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_2_all_surfaces
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_3_all_surfaces
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_4_all_surfaces
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_all_surfaces
#print axioms TwoAxisHelicoid.Paper.surfaceSpinHomologyQuadratic_difference

