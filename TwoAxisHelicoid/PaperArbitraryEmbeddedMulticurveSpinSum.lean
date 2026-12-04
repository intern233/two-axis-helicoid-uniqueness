import TwoAxisHelicoid.PaperFiniteParallelTransversality

/-! For any two actual embedded multicurves, construct a smooth embedded
multicurve representing the sum, with corrected spin equal to the two
original spins plus their singular mod-two intersection pairing. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y I J : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Fintype I] [Fintype J]

def spinEmbeddedTotalH1 (u : I→SpinEmbeddedCircle Y) : geometricSingularH1 Y := ∑ i,(u i).homology

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] [Fintype I] in
theorem spin_pack_embedded_family (u : I→RegularSpinCurve Y)
    (su : ∀ i,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter (u i).map)) (inj : Function.Injective (spinFamilyMap u)) :
    ∃ w : I→SpinEmbeddedCircle Y,spinEmbeddedFamilyApart w ∧ ∀ i,(w i).curve=u i := by
  have single (i : I) : Function.Injective (u i).map := by
    intro q t e
    have matched : (⟨i,q⟩ : SpinFamilyDomain I)=⟨i,t⟩ := inj e
    exact congrArg (fun x : SpinFamilyDomain I=>x.2) matched
  refine ⟨fun i=>⟨u i,su i,single i⟩,?_,fun _=>rfl⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,e⟩ ⟨t,et⟩
  have matched : (⟨i,q⟩ : SpinFamilyDomain I)=⟨j,t⟩ := inj (e.trans et.symm)
  exact ne (congrArg Sigma.fst matched)

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

def spinEmbeddedTotalValue (u : I→SpinEmbeddedCircle Y) : ZMod 2 := ∑ i,(u i).curve.spinValue E μ hμ

theorem arbitrary_embedded_multicurve_spin_sum (gen : spinEmbeddedCirclesGenerate Y)
    (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y) (au : spinEmbeddedFamilyApart u) (av : spinEmbeddedFamilyApart v) :
    ∃ (T : Type) (_ : Fintype T) (w : T→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart w ∧
      spinEmbeddedTotalH1 w=spinEmbeddedTotalH1 u+spinEmbeddedTotalH1 v ∧
      spinEmbeddedTotalValue E μ hμ w=spinEmbeddedTotalValue E μ hμ u+spinEmbeddedTotalValue E μ hμ v+
        spinSurfaceIntersection gen (spinEmbeddedTotalH1 u) (spinEmbeddedTotalH1 v) := by
  classical
  obtain ⟨v',av',tr,homeq,spineq⟩ := finite_embedded_curves_have_spin_preserving_transverse_parallels E μ hμ u v av
  let D := spinEmbeddedSumFamily u v'
  have crossing := transverse_family_count_is_homological_intersection gen u v' au av' tr
  change ((spinCurveMultipleImage (spinFamilyMap D)).ncard:ZMod 2)=spinSurfaceIntersection gen (spinEmbeddedTotalH1 u) (spinEmbeddedTotalH1 v') at crossing
  obtain ⟨T,inst,k,sk,emb,hk,pk⟩ := finite_ordinary_spin_family_embedded_resolution E μ hμ D (spinEmbeddedSumFamily_good u v' au av' tr)
  obtain ⟨w,aw,eq⟩ := spin_pack_embedded_family k sk emb.injective
  have h1 : spinEmbeddedTotalH1 v'=spinEmbeddedTotalH1 v := Finset.sum_congr rfl (fun j _=>homeq j)
  have s1 : spinEmbeddedTotalValue E μ hμ v'=spinEmbeddedTotalValue E μ hμ v := Finset.sum_congr rfl (fun j _=>spineq j)
  have hD : spinFamilyH1 D=spinEmbeddedTotalH1 u+spinEmbeddedTotalH1 v' := by
    simp only [spinFamilyH1,D,spinEmbeddedSumFamily,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,spinEmbeddedTotalH1,SpinEmbeddedCircle.homology]
  have pD : spinFamilyValue E μ hμ D=spinEmbeddedTotalValue E μ hμ u+spinEmbeddedTotalValue E μ hμ v' := by
    simp only [spinFamilyValue,D,spinEmbeddedSumFamily,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,spinEmbeddedTotalValue]
  have hw : spinEmbeddedTotalH1 w=spinFamilyH1 k := Finset.sum_congr rfl (fun i _=>congrArg (fun a : RegularSpinCurve Y=>geometricCircleHomologyClass a.map) (eq i))
  have pw : spinEmbeddedTotalValue E μ hμ w=spinFamilyValue E μ hμ k := Finset.sum_congr rfl (fun i _=>congrArg (fun a : RegularSpinCurve Y=>a.spinValue E μ hμ) (eq i))
  refine ⟨T,inst,w,aw,?_,?_⟩
  · rw [hw,hk,hD,h1]
  · rw [pw,pk,correctedFamilySpin,pD,crossing,s1,h1]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrary_embedded_multicurve_spin_sum
