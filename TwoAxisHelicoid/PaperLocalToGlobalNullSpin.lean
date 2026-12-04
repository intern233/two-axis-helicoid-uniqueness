import TwoAxisHelicoid.PaperPrecompactSpinHomologyLocalization
import TwoAxisHelicoid.PaperGeometricQuadraticDescentCriterion

/-! The missing boundary-spin statement is local on relatively compact
connected open subdomains, including on surfaces with infinitely many ends.
This uses a compact actual singular filling and the restricted spin line. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology TopologicalSpace Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def SpinEmbeddedCircle.includeOpen (U : Opens Y) (u : SpinEmbeddedCircle U) : SpinEmbeddedCircle Y :=
  let m := (openSubsetContinuousInclusion U).comp u.curve.map
  let sm := (openSubsetRealInclusion U).contMDiff.comp u.smooth
  ⟨⟨m,sm.of_le (by simp),u.curve.regular⟩,sm,Subtype.val_injective.comp u.injective⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinEmbeddedFamilyApart.includeOpen {J : Type} (U : Opens Y) (u : J→SpinEmbeddedCircle U) (au : spinEmbeddedFamilyApart u) :
    spinEmbeddedFamilyApart (fun j=>(u j).includeOpen U) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,rfl⟩ ⟨t,h⟩
  exact Set.disjoint_left.mp (au ne) (mem_range_self q) ⟨t,Subtype.ext h⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem certified_open_lift_embedded_curve (U : Opens Y) (u : SpinEmbeddedCircle Y) (v : C(OrientationCircle,U))
    (eq : ∀ t,(v t:Y)=u.curve.map t) :
    ∃ w : SpinEmbeddedCircle U,w.curve.map=v ∧ (w.includeOpen U).curve.map=u.curve.map := by
  have g : (openSubsetContinuousInclusion U).comp v=u.curve.map := ContinuousMap.ext eq
  have smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v) := by
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter ((openSubsetContinuousInclusion U).comp v))
    rw [g]
    exact u.smooth
  have regular (t : ℝ) : surfaceCurveVelocity v t≠0 := by
    change surfaceCurveVelocity ((openSubsetContinuousInclusion U).comp v) t≠0
    rw [g]
    exact u.curve.regular t
  have inj : Function.Injective v := fun {q t} e=>u.injective ((eq q).symm.trans ((congrArg Subtype.val e).trans (eq t)))
  exact ⟨⟨⟨v,smooth.of_le (by simp),regular⟩,smooth,inj⟩,rfl,g⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinValue_congr_curve_map {u v : RegularSpinCurve Y} (eq : u.map=v.map) :
    u=v := by cases u;cases v;cases eq;rfl

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

omit [T2Space Y] in
theorem spinEmbeddedTotalValue_includeOpen {J : Type} [Fintype J] (U : Opens Y) (u : J→SpinEmbeddedCircle U) :
    spinEmbeddedTotalValue E μ hμ (fun j=>(u j).includeOpen U)=
      spinEmbeddedTotalValue (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ) (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ) u :=
    Finset.sum_congr rfl (fun j _=>paper_lemma_8_2_part_3_general_surface_curve U E μ hμ (u j).curve.map (u j).curve.smooth (u j).curve.regular)

theorem null_embedded_spin_local_to_precompact_domains [ConnectedSpace Y] :
    nullEmbeddedSpinVanishes E μ hμ ↔ ∀ (U : Opens Y),IsCompact (closure (U : Set Y)) → IsPathConnected (U : Set Y) →
      nullEmbeddedSpinVanishes (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ) (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ) := by
  classical
  constructor
  · intro ambient U _ _ J inst u au null
    rw [←spinEmbeddedTotalValue_includeOpen E μ hμ U u]
    apply ambient J _ (au.includeOpen U u)
    have eq := congrArg (geometricSingularH1Map (openSubsetContinuousInclusion U)) null
    simp only [spinEmbeddedTotalH1,map_sum,map_zero,SpinEmbeddedCircle.homology,geometricCircleHomologyClass_map] at eq
    exact eq
  · intro localVan J inst u au null
    obtain ⟨U,V,compact,path,hv,zero⟩ := surface_null_circle_family_localizes_in_connected_precompact_open (fun j=>(u j).curve.map) null
    choose w ev eq using fun j=>certified_open_lift_embedded_curve U (u j) (V j) (hv j)
    have apart : spinEmbeddedFamilyApart w := by
      intro i j ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨q,rfl⟩ ⟨t,h⟩
      have l : ((w i).curve.map q:Y)=(u i).curve.map q := DFunLike.congr_fun (eq i) q
      have r : ((w j).curve.map t:Y)=(u j).curve.map t := DFunLike.congr_fun (eq j) t
      exact Set.disjoint_left.mp (au ne) (mem_range_self q) ⟨t,r.symm.trans ((congrArg Subtype.val h).trans l)⟩
    have nullU : spinEmbeddedTotalH1 w=0 := by simpa only [spinEmbeddedTotalH1,SpinEmbeddedCircle.homology,ev] using zero
    have eqv : spinEmbeddedTotalValue E μ hμ u=spinEmbeddedTotalValue E μ hμ (fun j=>(w j).includeOpen U) :=
      Finset.sum_congr rfl (fun j _=>congrArg (fun v : RegularSpinCurve Y=>v.spinValue E μ hμ) (spinValue_congr_curve_map (eq j)).symm)
    rw [eqv,spinEmbeddedTotalValue_includeOpen]
    exact localVan U compact path J w apart nullU

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_embedded_spin_local_to_precompact_domains
