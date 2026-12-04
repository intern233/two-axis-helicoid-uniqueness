import TwoAxisHelicoid.PaperSpinMarkedCoordinateDerivative
import TwoAxisHelicoid.PaperSmoothSpinSquarePullback

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Complex Manifold
open scoped Topology Manifold ContDiff Bundle
open scoped SmoothPlanarSpin
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (f:ContMDiffMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y Z ∞)
variable (E:Z→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

def spinMarkedPullbackSquare (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Z))
    (p:Bundle.TotalSpace ℂ (f *ᵖ E)) : SurfaceCotangentTotal (Y:=Y) :=
  ⟨p.1,spinMarkCotangentPull f p.1 (μ ⟨f p.1,p.2⟩).2⟩

omit [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z] [∀ b,IsScalarTower ℝ ℂ (E b)] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] in
theorem spinMarkedPullback_projection_smooth :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun p:Bundle.TotalSpace ℂ (f *ᵖ E)=>(⟨f p.1,p.2⟩:Bundle.TotalSpace ℂ E)) := by
  intro p
  have h:=(Bundle.contMDiffAt_totalSpace.mp (contMDiffAt_id :
    ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (id : Bundle.TotalSpace ℂ (f *ᵖ E)→_) p)).2
  exact Bundle.contMDiffAt_totalSpace.mpr ⟨(f.contMDiff _).comp p (Bundle.contMDiffAt_proj _),h⟩

omit [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] in
theorem spinMarkedPullbackSquare_smooth (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Z)) (sq:IsSurfaceSpinSquare E μ) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ→L[ℂ]ℂ)) ∞ (spinMarkedPullbackSquare f E μ) := by
  let P:=Bundle.TotalSpace ℂ (f *ᵖ E)
  let η:=fun p:P=>(show ℂ→L[ℂ]ℂ from (μ ⟨f p.1,p.2⟩).2)
  let original:=fun p:P=>(⟨f p.1,η p⟩ : SurfaceCotangentTotal (Y:=Z))
  have normed (p:P) : original p=μ ⟨f p.1,p.2⟩ := by
    have eq:=sq.1 (⟨f p.1,p.2⟩:Bundle.TotalSpace ℂ E)
    dsimp [original,η]
    cases h:μ ⟨f p.1,p.2⟩ with
    | mk a v=>rw [h] at eq;dsimp only at eq;subst a;rfl
  have smooth : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ→L[ℂ]ℂ)) ∞ original := by
    rw [funext normed]
    exact sq.2.2.2.comp (spinMarkedPullback_projection_smooth f E)
  intro p
  have pp : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ (fun x:P=>x.1) p:=Bundle.contMDiffAt_proj _
  let c:=fun x:P=>(trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Z)) (f p.1) (original x)).2
  have cc : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ→L[ℂ]ℂ) ∞ c p:=(Bundle.contMDiffAt_totalSpace.mp (smooth p)).2
  have cc1:=((ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp p cc
  have der:=(spinMark_local_derivative_smooth f f.contMDiff p.1).comp p pp
  have mulsmooth : ContDiff ℝ ∞ (fun z : ℂ × ℂ =>z.1*z.2):=contDiff_fst.mul contDiff_snd
  have prodc:=mulsmooth.contMDiff.contMDiffAt.comp p (cc1.prodMk_space der)
  have sc : ContDiff ℝ ∞ (complexCovectorCoefficientEquiv.symm : ℂ→(ℂ→L[ℂ]ℂ)):=complexCovectorCoefficientEquiv.symm.contDiff.restrict_scalars ℝ
  have ss:=sc.contMDiff.contMDiffAt.comp p prodc
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨pp,ss.congr_of_eventuallyEq ?_⟩
  have ey:=(pp.continuousAt) ((chartAt ℂ p.1).open_source.mem_nhds (mem_chart_source ℂ p.1))
  have ez:=((f.contMDiff.continuous.continuousAt).comp pp.continuousAt) ((chartAt ℂ (f p.1)).open_source.mem_nhds (mem_chart_source ℂ (f p.1)))
  filter_upwards [ey,ez] with x hy hz
  apply complexCovectorCoefficientEquiv.injective
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  exact spinMark_pull_coordinate f p.1 x.1 hy hz (η x)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMarkedPullbackSquare_smooth
