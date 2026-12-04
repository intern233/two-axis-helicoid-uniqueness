import TwoAxisHelicoid.PaperEmbeddedLeafFluxPotential

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Any continuous physical parametrization on an embedded regular
disk lifts to its actual parameter, smoothly wherever the physical map
is smooth. -/
theorem embedded_regular_disk_smooth_physical_lift
    (Z Y:ℂ→E3)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧ Injective (fderiv ℝ Z z))
    (cy:Continuous Y)(ins:∀z,Y z∈range (fun w:complexUnitDisk=>Z (w:ℂ))):
    ∃G:ℂ→ℂ,Continuous G ∧ (∀z,G z∈complexUnitDisk ∧ Z (G z)=Y z) ∧
      ∀z,ContDiffAt ℝ ∞ Y z → ContDiffAt ℝ ∞ G z:=by
  classical
  let X:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  let _ : Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let f(v:ℂ):=invFun X (Y v)
  have eq(v:ℂ):X (f v)=Y v:=invFun_eq (ins v)
  have cf:Continuous f:=emb.continuous_iff.mpr (show Continuous (X ∘ f) from (funext eq: X ∘ f=Y) ▸ cy)
  let G(v:ℂ):ℂ:=(f v:ℂ)
  have eqG:Z ∘ G=Y:=funext eq
  refine ⟨G,continuous_subtype_val.comp cf,fun z=>⟨(f z).property,eq z⟩,?_⟩
  intro z sy
  have hz:G z∈complexUnitDisk:=(f z).property
  have xs:ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) (G z):=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo _ hz).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have sZ:ContDiffAt ℝ ∞ Z (G z):=by
    convert coordinateToEuclidean.contDiff.contDiffAt.comp (G z) xs using 1
    exact (funext (fun w=>surfaceEuclidean_toCartesian (Z w))).symm
  exact contDiffAt_of_comp_immersion sZ (geo _ hz).2 (continuous_subtype_val.comp cf).continuousAt (eqG ▸ sy)

/-- The Cauchy--Riemann identity for any chosen analytic primitive
whose real part agrees locally with the given height. -/
theorem holomorphic_conjugate_real_derivative {F:ℂ→ℂ}{h:ℂ→ℝ}{z:ℂ}(an:DifferentiableAt ℂ F z)
    (eq:(Complex.reCLM ∘ F)=ᶠ[𝓝 z] h)(v:ℂ):
    fderiv ℝ (Complex.imCLM ∘ F) z v= -fderiv ℝ h z (I*v):=by
  let D:=fderiv ℂ F z
  let E:=D.restrictScalars ℝ
  have dF:HasFDerivAt F E z:=an.hasFDerivAt.restrictScalars ℝ
  rw [((Complex.reCLM.hasFDerivAt.comp z dF).congr_of_eventuallyEq eq.symm).fderiv,
    (Complex.imCLM.hasFDerivAt.comp z dF).fderiv]
  change (E v).im= -(E (I*v)).re
  have mul:E (I*v)=I*E v:=D.map_smul I v
  rw [mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_neg]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_regular_disk_smooth_physical_lift
#print axioms TwoAxisHelicoid.Paper.holomorphic_conjugate_real_derivative
