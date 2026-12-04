import TwoAxisHelicoid.PaperConformalPhysicalFluxPrimitive

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On an embedded conformal harmonic disk the conjugate height
descends to a single physical function. On every smooth physical
curve its derivative is bounded by speed and vanishes whenever the
velocity lies along the height axis. -/
theorem embedded_disk_physical_flux_potential
    (Z:ℂ→E3)(m:E3)(unit:‖m‖=1)(Λ:Set E3)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>Z (w:ℂ))=Λ)
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
      Injective (fderiv ℝ Z z)):
    ∃(φ:E3→ℝ)(F:ℂ→ℂ),AnalyticOnNhd ℂ F complexUnitDisk ∧
      (∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) m ∧ (F z).im=φ (Z z)) ∧ ContinuousOn φ Λ ∧
      ∀(γ:ℝ→E3),Continuous γ→(∀t,γ t∈Λ)→∀t,ContDiffAt ℝ ∞ γ t →
        DifferentiableAt ℝ (φ ∘ γ) t ∧ |deriv (φ ∘ γ) t|≤‖deriv γ t‖ ∧
          (∀c:ℝ,deriv γ t=c • m→deriv (φ ∘ γ) t=0):=by
  classical
  obtain ⟨F,an,re,law⟩:=conformal_disk_height_conjugate_is_physical_flux Z m unit (fun z hz=>⟨(geo z hz).1,(geo z hz).2.1⟩)
  let X:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  let _ : Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let f:=invFun X
  have right(v:E3)(vL:v∈Λ):X (f v)=v:=invFun_eq (show v∈range X from by change v∈range (fun w:complexUnitDisk=>Z (w:ℂ));rwa [ran])
  let H:=Complex.imCLM ∘ F
  let φ(v:E3):=H (f v:ℂ)
  have fcont:Continuous (fun x:Λ=>f x):=emb.continuous_iff.mpr (by
    show Continuous (X ∘ fun x:Λ=>f x)
    have eq:(X ∘ fun x:Λ=>f x)=Subtype.val:=funext fun x=>right x x.property
    rw [eq];exact continuous_subtype_val)
  have hc:ContinuousOn H complexUnitDisk:=Complex.continuous_im.comp_continuousOn an.continuousOn
  have cφ:ContinuousOn φ Λ:=continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hc).comp fcont)
  have imag(z:ℂ)(hz:z∈complexUnitDisk):(F z).im=φ (Z z):=by
    have h:f (Z z)=⟨z,hz⟩:=emb.injective (right _ (ran ▸ mem_range_self (⟨z,hz⟩:complexUnitDisk)))
    change (F z).im=H (f (Z z):ℂ)
    rw [h];rfl
  refine ⟨φ,F,an,fun z hz=>⟨re z hz,imag z hz⟩,cφ,?_⟩
  intro γ cg within t sm
  let G(a:ℝ):ℂ:=(f (γ a):ℂ)
  have pos:G t∈complexUnitDisk:=(f (γ t)).property
  have fact:Z ∘ G=γ:=funext fun a=>right (γ a) (within a)
  have cG:Continuous G:=continuous_subtype_val.comp (fcont.comp (cg.subtype_mk within))
  have xs:ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) (G t):=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo _ pos).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have sZ:ContDiffAt ℝ ∞ Z (G t):=by
    convert coordinateToEuclidean.contDiff.contDiffAt.comp (G t) xs using 1
    exact (funext (fun w=>surfaceEuclidean_toCartesian (Z w))).symm
  have sG:ContDiffAt ℝ ∞ G t:=contDiffAt_of_comp_immersion sZ (geo _ pos).2.2 cG.continuousAt (fact ▸ sm)
  have sH:DifferentiableAt ℝ H (G t):=Complex.imCLM.differentiableAt.comp _ ((an _ pos).differentiableAt.restrictScalars ℝ)
  have gder:HasDerivAt G (deriv G t) t:=(sG.differentiableAt (by simp)).hasDerivAt
  have vel:deriv γ t=fderiv ℝ Z (G t) (deriv G t):=by
    rw [←fact];exact ((sZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t gder).deriv
  have eqF:φ ∘ γ=H ∘ G:=rfl
  have dH:= sH.hasFDerivAt.comp_hasDerivAt t gder
  have flux:deriv (φ ∘ γ) t=fderiv ℝ H (G t) (deriv G t):=eqF ▸ dH.deriv
  refine ⟨eqF ▸ dH.differentiableAt,?_,?_⟩
  · rw [flux,vel]
    exact (law _ pos _).2.1
  · intro c h
    rw [flux]
    exact (law _ pos _).2.2 c (vel ▸ h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_disk_physical_flux_potential
