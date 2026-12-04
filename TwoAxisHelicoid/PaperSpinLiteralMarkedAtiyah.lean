import TwoAxisHelicoid.PaperSpinMarkedGlobalDeformation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Bundle Topology Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold Cp ω X]
variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ)

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- H⁰ of the original smooth spin square is canonically the vector space of
holomorphic sections for every compatible atlas of Definition 8.1(3). -/
theorem spin_actual_H0_dimension_in_holomorphic_atlas (A:SpinHolomorphicAtlas E μ) :
    finrank ℂ (surfaceOriginalSpinH0 E μ sq)=
      (letI:=A.fb; letI:=A.vb; letI:=A.ha; finrank ℂ (ContMDiffSection Cp ℂ ω E)) := by
  rw [surfaceOriginalSpinH0_eq_range E μ sq A]
  let := A.fb
  let := A.vb
  let := A.ha
  let L:=spinAtlasSectionInclusion E μ A
  have inj:Function.Injective L:=by intro s t h;ext x;exact congrFun h x
  exact (LinearEquiv.ofInjective L inj).finrank_eq.symm

/-- Lemma 8.2(6) in the order and with the H⁰ appearing in the paper.
The mark is the remaining smooth classification input. -/
theorem SpinOddBranchModel.literal_8_2_6_of_oriented_marking (B:SpinOddBranchModel) (realS:∀ e∈B.S,e.im=0)
    (M:X ≃ₘ^∞⟮Rp,Rp⟯ B.Curve) (orient:∀ x,0<LinearMap.det (mfderiv Rp Rp M x).toLinearMap) :
    letI:=complexLineBundle_scalar_compatible E
    ∀ A:SpinHolomorphicAtlas E μ, compactSurfaceSpinArf E μ sq=
      (letI:=A.fb; letI:=A.vb; letI:=A.ha; (-1:ℝ)^finrank ℂ (ContMDiffSection Cp ℂ ω E)) := by
  let := complexLineBundle_scalar_compatible E
  intro A
  have dim:=spin_actual_H0_dimension_in_holomorphic_atlas E μ sq A
  exact (B.actual_Atiyah_parity_of_oriented_marking E μ sq realS M orient).symm.trans (congrArg ((-1:ℝ)^·) dim)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_H0_dimension_in_holomorphic_atlas
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.literal_8_2_6_of_oriented_marking
