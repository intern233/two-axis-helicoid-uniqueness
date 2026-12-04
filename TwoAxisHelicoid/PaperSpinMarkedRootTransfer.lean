import TwoAxisHelicoid.PaperSpinMarkedVelocityRatio
import TwoAxisHelicoid.PaperSpinMarkedVelocityChain
import TwoAxisHelicoid.PaperSpinMarkedPullbackSmooth

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Complex Manifold
open scoped Topology Manifold ContDiff Bundle
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (f:ContMDiffMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y Z ∞)
variable (E:Z→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

def spinBundleScale (c:ℂ) (w:Bundle.TotalSpace ℂ E) : Bundle.TotalSpace ℂ E:=⟨w.1,c • w.2⟩

omit [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem spinBundleScale_injective {c:ℂ} (nz:c≠0) : Injective (spinBundleScale E c) := by
  intro p q h
  have cancel (p:Bundle.TotalSpace ℂ E) : spinBundleScale E c⁻¹ (spinBundleScale E c p)=p := by
    rcases p with ⟨b,w⟩
    apply congrArg (Bundle.TotalSpace.mk b)
    change c⁻¹ • (c • w)=w
    rw [smul_smul,inv_mul_cancel₀ nz,one_smul]
  exact (cancel p).symm.trans ((congrArg (spinBundleScale E c⁻¹) h).trans (cancel q))

omit [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] in
theorem spinBundleScale_curve_continuous (c:C(unitInterval,ℂ)) (v:C(unitInterval,Bundle.TotalSpace ℂ E)) :
    Continuous (fun t=>spinBundleScale E (c t) (v t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [FiberBundle.continuousAt_totalSpace]
  have hv:=(FiberBundle.continuousAt_totalSpace ℂ _).mp (v.continuous.continuousAt (x:=t))
  refine ⟨hv.1,?_⟩
  let e:=trivializationAt ℂ E (v t).1
  have src:∀ᶠ s in 𝓝 t,(v s).1∈e.baseSet:=hv.1 (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ _ _))
  refine (c.continuous.continuousAt.mul hv.2).congr_of_eventuallyEq ?_
  filter_upwards [src] with s hs
  exact (e.linear ℂ hs).map_smul (c s) (v s).2

def spinMarkedPush (w:Bundle.TotalSpace ℂ (f *ᵖ E)) : Bundle.TotalSpace ℂ E:=⟨f w.1,w.2⟩

omit [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z] [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem spinMarkedPush_injective_same_base {p q:Bundle.TotalSpace ℂ (f *ᵖ E)} (eq:p.1=q.1)
    (h:spinMarkedPush f E p=spinMarkedPush f E q) : p=q := by
  rcases p with ⟨y,v⟩
  rcases q with ⟨z,w⟩
  change y=z at eq;subst z
  have eqv : (show E (f y) from v)=w := (Bundle.TotalSpace.mk_inj (b:=f y) (F:=ℂ) (E:=E)).mp h
  exact congrArg (Bundle.TotalSpace.mk y) eqv

theorem spinMark_curve_normalizer (oriented:∀ y,0<LinearMap.det (spinMarkDerivative f y).toLinearMap)
    (u:C(OrientationCircle,Y)) (sm:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter u))
    (reg:∀ t,surfaceCurveVelocity u t≠0) :
    ∃ c:C(unitInterval,ℂ), (∀ s,c s≠0) ∧ c 1=c 0 ∧ ∀ s,
      (c s)^2*spinMarkRatio (spinMarkDerivative f (u (s.val:OrientationCircle))) (surfaceCurveVelocity u s.val)=1 := by
  let R:=fun t:unitInterval=>spinMarkRatio (spinMarkDerivative f (u (t.val:OrientationCircle))) (surfaceCurveVelocity u t.val)
  have cr:=spinMark_curve_ratio_continuous f oriented u sm reg
  have pos (s:unitInterval) : 0<(R s).re := (spinMark_positive_unit ((spinMark_positive_det_iff _).mp (oriented _)) (reg s.val)).2.2
  have root (s:unitInterval) : Complex.sqrt (R s)≠0 := by
    intro z
    have sq:=complex_sqrt_square (R s)
    rw [z,zero_pow (by decide)] at sq
    have p:=pos s
    rw [←sq] at p
    exact lt_irrefl _ p
  let c:C(unitInterval,ℂ):=⟨fun s=>(Complex.sqrt (R s))⁻¹,(Complex.continuousOn_sqrt.comp_continuous cr (fun t=>Or.inl (pos t))).inv₀ root⟩
  have same:R 1=R 0:=by dsimp [R];rw [show surfaceCurveVelocity u 1=surfaceCurveVelocity u 0 by simpa using surfaceCurveVelocity_periodic u 0];rw [show ((1:ℝ):OrientationCircle)=((0:ℝ):OrientationCircle) by simp [AddCircle.coe_period]];simp
  refine ⟨c,fun t=>inv_ne_zero (root t),congrArg (fun w:ℂ=>(Complex.sqrt w)⁻¹) same,?_⟩
  intro s
  change (Complex.sqrt (R s))⁻¹^2*R s=1
  rw [inv_pow,complex_sqrt_square,inv_mul_cancel₀ (by intro z;have p:=pos s;rw [z] at p;exact lt_irrefl _ p)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_curve_normalizer
