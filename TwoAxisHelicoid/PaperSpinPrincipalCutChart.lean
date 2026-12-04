import TwoAxisHelicoid.PaperOriginalSpinCokernelBound
import TwoAxisHelicoid.PaperPrescribedSpinLaurentGerms

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y)

/-- The nested coordinate neighbourhood used to cut off arbitrary prescribed
polar data. It compares the specified marked chart and spin frame with the
actual bundle trivialization at the marked point. -/
structure SpinPrincipalCutChart where
  V : Set ℂ
  open_V : IsOpen V
  center : (chartAt ℂ p) p∈V
  conditions : ∀ z∈V, z∈(chartAt ℂ p).target ∧ (chartAt ℂ p).symm z∈spinLocalChartDomain E p ∧
    (chartAt ℂ p).symm z∈d.source ∧ AnalyticAt ℂ (bundleSectionLocalCoefficient E u p p) z
  cut : ℂ → ℂ
  smooth : ContDiff ℝ ∞ cut
  compact : HasCompactSupport cut
  one : cut =ᶠ[𝓝 (chartAt ℂ p p)] fun _=>1
  inside : tsupport cut⊆V

theorem spinPrincipalCutChart_exists (hp : p∈d.source)
    (hu : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p) :
    Nonempty (SpinPrincipalCutChart E p d u) := by
  let c := chartAt ℂ p
  let e := trivializationAt ℂ E p
  let z₀ := c p
  have base : p∈spinLocalChartDomain E p := ⟨mem_chart_source ℂ p,mem_baseSet_trivializationAt ℂ E p⟩
  have ct := c.map_source base.1
  have dir := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) ct
  have point : c.symm z₀=p := c.left_inv base.1
  have analytic : AnalyticAt ℂ (bundleSectionLocalCoefficient E u p p) z₀ := by
    have θ := (e.contMDiffAt_section_iff base.2).1 hu
    exact ((point ▸ θ).comp z₀ dir).contDiffAt.analyticAt
  have dom : IsOpen (spinLocalChartDomain E p) := c.open_source.inter e.open_baseSet
  have inside : c.symm z₀∈spinLocalChartDomain E p ∩ d.source := by rw [point];exact ⟨base,hp⟩
  have near : ∀ᶠ z in 𝓝 z₀,z∈c.target ∧ c.symm z∈spinLocalChartDomain E p ∧ c.symm z∈d.source ∧
      AnalyticAt ℂ (bundleSectionLocalCoefficient E u p p) z := by
    filter_upwards [c.open_target.mem_nhds ct,(c.continuousAt_symm ct).eventually ((dom.inter d.open_source).mem_nhds inside),
      analytic.eventually_analyticAt] with z hz g h using ⟨hz,g.1,g.2,h⟩
  obtain ⟨V,sub,Vop,center⟩ := mem_nhds_iff.mp near
  obtain ⟨S,Sc,inn,SV⟩ := exists_compact_between (isCompact_singleton (x:=z₀)) Vop (singleton_subset_iff.mpr center)
  obtain ⟨χ,one,zero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,ℂ) (n:=⊤) (isClosed_singleton (x:=z₀)) inn
  let cut := fun z : ℂ=>(χ z:ℂ)
  have supp : tsupport cut ⊆ S := by
    apply closure_minimal _ Sc.isClosed
    intro x hx
    by_contra outside
    exact hx (by simp [cut,zero x outside])
  refine ⟨⟨V,Vop,center,sub,cut,Complex.ofRealCLM.contDiff.comp χ.contMDiff.contDiff,
    Sc.of_isClosed_subset (isClosed_tsupport cut) supp,?_,supp.trans SV⟩⟩
  filter_upwards [one.filter_mono (nhds_le_nhdsSet (mem_singleton z₀))] with z hz
  simp [cut,hz]

variable {E p d u} (C : SpinPrincipalCutChart E p d u)

omit [∀ b,AddCommGroup (E b)] [IsManifold 𝓘(ℂ) ω Y] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinPrincipalCutChart_insideJoint : tsupport C.cut⊆(chartAt ℂ p) '' spinLocalChartDomain E p := by
  intro z hz
  have h := C.conditions z (C.inside hz)
  exact ⟨_,h.2.1,(chartAt ℂ p).right_inv h.1⟩

def spinPlanePolarCoefficient (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n)) (z : ℂ) : ℂ :=
  let t := (chartAt ℂ p).symm.trans d
  spinPrincipalNumerator n ell (t z)/(t z)^n * bundleSectionLocalCoefficient E u p p z

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinPlanePolarCoefficient_analytic_off (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0)
    (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n)) (z : ℂ) (hz : z∈C.V) (ne : z ≠ chartAt ℂ p p) :
    AnalyticAt ℂ (spinPlanePolarCoefficient (u:=u) (p:=p) (d:=d) n ell) z := by
  let c := chartAt ℂ p
  let t := c.symm.trans d
  have h := C.conditions z hz
  have ana : AnalyticAt ℂ t z := (complexAtlas_realized_transition (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) hd ⟨h.1,h.2.2.1⟩).analyticAt
  have nz : t z≠0 := by
    intro no
    have same : c.symm z=p := d.injOn h.2.2.1 hp (no.trans h0.symm)
    exact ne ((c.right_inv h.1).symm.trans (congrArg c same))
  exact (((spinPolePolynomial_analytic n _ (t z)).comp ana).div (ana.pow n) (pow_ne_zero n nz)).mul h.2.2.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPrincipalCutChart_exists
#print axioms TwoAxisHelicoid.Paper.spinPlanePolarCoefficient_analytic_off
