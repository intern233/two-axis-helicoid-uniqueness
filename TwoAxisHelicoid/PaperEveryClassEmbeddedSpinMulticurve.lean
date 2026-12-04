import TwoAxisHelicoid.PaperEmbeddedSpinMulticurveResolution

/-! A given mod-two singular class of a connected spin Riemann surface is
represented by a smooth regular multicurve whose entire disjoint union embeds. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinSingletonFamily (u : RegularSpinCurve Y) : Unit→RegularSpinCurve Y := fun _=>u

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinSingletonFamily_params (u : RegularSpinCurve Y) :
    SpinFiberParam (spinFamilyMap (spinSingletonFamily u)) u.map := by
  let e : SpinFamilyDomain Unit ≃ OrientationCircle :=
    { toFun := fun x=>x.2
      invFun := fun q=>⟨(),q⟩
      left_inv := by rintro ⟨⟨⟩,q⟩;rfl
      right_inv := fun _=>rfl }
  exact ⟨e,fun _=>rfl⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinSingletonFamily_good (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (tr : surfaceCurveSelfTransverse u.map)
    (fin : (spinCurveMultipleImage u.map).Finite)
    (fib : ∀ p∈spinCurveMultipleImage u.map,∃ a b : OrientationCircle,a≠b ∧ u.map a=p ∧ u.map b=p ∧
      ∀ q,u.map q=p → q=a ∨ q=b) : GoodOrdinarySpinFamily (spinSingletonFamily u) := by
  have param := spinSingletonFamily_params u
  refine ⟨fun _=>su,?_,param.multipleImage ▸ fin,param.noTriple ?_⟩
  · rintro ⟨⟩ ⟨⟩ s t ne same
    exact tr s t (fun eq=>ne (congrArg (Sigma.mk ()) eq)) same
  · intro a b c ab ac bc e f
    have mult : u.map a∈spinCurveMultipleImage u.map := ⟨a,b,ab,rfl,e.symm⟩
    obtain ⟨x,y,_,_,_,two⟩ := fib _ mult
    rcases two a rfl with ha|ha <;> rcases two b e.symm with hb|hb <;> rcases two c f.symm with hc|hc <;> grind

theorem surfaceSingularH1_embedded_spin_multicurve_representative [PathConnectedSpace Y]
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ) (c : geometricSingularH1 Y) :
    ∃ (J : Type) (_ : Fintype J) (w : J→RegularSpinCurve Y),
      (∀ j,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (w j).map)) ∧ IsEmbedding (spinFamilyMap w) ∧ spinFamilyH1 w=c := by
  obtain ⟨u,su,cls,tr,fin,fib⟩ := surfaceSingularH1_ordinary_double_point_representative c
  obtain ⟨J,inst,w,sm,em,cl,_⟩ := finite_ordinary_spin_family_embedded_resolution E μ hμ (spinSingletonFamily u)
    (spinSingletonFamily_good u su tr fin fib)
  refine ⟨J,inst,w,sm,em,cl.trans ?_⟩
  simpa [spinFamilyH1,spinSingletonFamily] using cls

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surfaceSingularH1_embedded_spin_multicurve_representative
