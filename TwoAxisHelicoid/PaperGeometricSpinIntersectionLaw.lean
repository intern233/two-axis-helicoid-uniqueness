import TwoAxisHelicoid.PaperTransverseEmbeddedPairValues
import TwoAxisHelicoid.PaperEveryClassEmbeddedSpinMulticurve

/-! The geometric quadratic formula for any two transverse embedded closed
curves, including any finite number of intersections. The sum class and the
count-corrected true spin are evaluated on the same geometrically constructed
embedded multicurve. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem embedded_pair_has_geometric_spin_intersection_sum
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ) (u v : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (iu : Function.Injective u.map) (iv : Function.Injective v.map) (tr : spinCurvesMutuallyTransverse u.map v.map) :
    ∃ (J : Type) (_ : Fintype J) (w : J→RegularSpinCurve Y),
      (∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (w j).map)) ∧ IsEmbedding (spinFamilyMap w) ∧
      spinFamilyH1 w=geometricCircleHomologyClass u.map+geometricCircleHomologyClass v.map ∧
      spinFamilyValue E μ hμ w=u.spinValue E μ hμ+v.spinValue E μ hμ+((range u.map ∩ range v.map).ncard:ZMod 2) := by
  let D := spinBoolFamily u v
  have param := spinBoolFamily_params u v
  have mult := param.multipleImage.trans (paired_injections_intersections (⇑u.map) (⇑v.map) iu iv).1
  obtain ⟨J,inst,w,sw,ew,hw,qw⟩ := finite_ordinary_spin_family_embedded_resolution E μ hμ D (embedded_pair_good_family u v su sv iu iv tr)
  refine ⟨J,inst,w,sw,ew,hw.trans ?_,qw.trans ?_⟩
  · simp only [spinFamilyH1,D,Fintype.sum_bool,spinBoolFamily]
  · simp only [correctedFamilySpin,spinFamilyValue,D,Fintype.sum_bool,spinBoolFamily,mult]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_pair_has_geometric_spin_intersection_sum
