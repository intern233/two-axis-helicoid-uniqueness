import TwoAxisHelicoid.PaperRawHeightExteriorMeasurement
import TwoAxisHelicoid.PaperReciprocalHeightInverse
import TwoAxisHelicoid.PaperProperEmbeddedHeightGaussOrder
import TwoAxisHelicoid.PaperActualHeightSimplePoleGaussLog
import TwoAxisHelicoid.PaperRawEssentialGauss
import TwoAxisHelicoid.PaperMeromorphicPrimitiveOrder

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology Function Bornology
open scoped Topology ContDiff Manifold

/-- Embeddedness and properness determine the pole order of the geometric Gauss
differential from its mere meromorphicity when geometric height has a double
pole. Both differentials belong to the given unmarked surface and the same chart. -/
theorem raw_meromorphic_gauss_differential_order_of_height_double_pole {M : Set E3}
    (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      let Y := (fun x : M => WithLp.ofLp (x:E3)) ∘ E.coord.symm
      MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
      meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ) →
      MeromorphicAt (immersionGaussLogDerivative Y) 0 →
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0 = ((-2:ℤ):WithTop ℤ) := by
  let _ := S
  let _ := hS.1
  intro E he Y heightMer heightOrder gaussMer
  obtain ⟨_,_,_,_,P,measures⟩ := raw_annular_horizontal_chart_data raw normal hS E he
  let H := P 2
  have hd : deriv H =ᶠ[𝓝[≠] (0:ℂ)] (fun z => immersionComplexCoefficient Y z 2) :=
    (measures 2).mono fun _ h => h.2.deriv
  have hmd : MeromorphicAt (deriv H) 0 := heightMer.congr hd.symm
  obtain ⟨hm,_,ho⟩ := meromorphic_primitive_order_of_negative_derivative
    ((measures 2).mono fun _ h => h.2.differentiableAt) hmd
    ((meromorphicOrderAt_congr hd).trans heightOrder) (by decide)
  have ho' : meromorphicOrderAt H 0 = ((-1:ℤ):WithTop ℤ) := by simpa using ho
  have reH : ∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).re=Y z 2 := (measures 2).mono fun _ h => h.1
  obtain ⟨J,logEq⟩ := raw_unmarked_simple_height_pole_gives_gauss_log raw normal hS E he H hm ho' reH
  have eqLog : immersionGaussMap Y =ᶠ[𝓝[≠] (0:ℂ)] (fun z => exp (J z)) := logEq.mono fun _ h => h.2
  have dJ : deriv J =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative Y := by
    filter_upwards [logEq,punctured_germ_eventually_local eqLog] with z pair loc
    unfold immersionGaussLogDerivative
    rw [pair.2, loc.deriv_eq, (pair.1.differentiableAt.hasDerivAt.cexp).deriv]
    field_simp
  have jm := meromorphic_primitive_of_meromorphic_derivative
    (logEq.mono fun _ h => h.1.differentiableAt) (gaussMer.congr dJ.symm)
  have jneg : meromorphicOrderAt J 0 < 0 := by
    by_contra! h
    obtain ⟨A,analytic,eq⟩ := jm.meromorphicOrderAt_nonneg_iff.mp h
    apply raw_height_pole_forces_essential_gauss raw normal hS E he heightMer heightOrder
    apply (analyticAt_cexp.comp analytic).meromorphicAt.congr
    filter_upwards [eq,eqLog] with z e j
    exact (congrArg exp e.symm).trans j.symm
  obtain ⟨k,ak,k0,dk,klim,_,dK,_⟩ := simple_pole_reciprocal_inverse_chart hm ho'
  let K := fun w : ℂ => k w⁻¹
  let G := J ∘ K
  obtain ⟨U,cofinal,inj,escape,measure⟩ := raw_simple_height_exterior_geometry raw normal hS E he H K hm reH klim dK
  let V := {w ∈ U | AnalyticAt ℂ K w ∧ AnalyticAt ℂ J (K w) ∧ immersionGaussMap Y (K w)=exp (G w)}
  have all : ∀ᶠ w : ℂ in cobounded ℂ, w∈V := by
    filter_upwards [cofinal,dK,klim.eventually logEq] with w hw hk hj
    exact ⟨hw,hk.1,hj⟩
  have same : (fun z : ℂ => G z⁻¹) = J ∘ k := by funext z; simp [G,K]
  have conjOrd : meromorphicOrderAt (fun z : ℂ => G z⁻¹) 0 = meromorphicOrderAt J 0 := by
    rw [same,meromorphicOrderAt_comp_of_deriv_ne_zero ak dk,k0]
  have conjMer : MeromorphicAt (fun z : ℂ => G z⁻¹) 0 := by
    rw [same]
    exact (k0 ▸ jm).comp_analyticAt ak
  have actual := proper_embedded_height_exterior_gauss_log_pole_simple (Y ∘ K) G
    (tendsto_inv₀_nhdsNE_zero.eventually all) (inj.mono (fun _ h => h.1))
    (fun w hw => (measure w hw.1).1) (fun w hw => by
      refine ⟨(hw.2.2.1.comp hw.2.1).differentiableAt,?_⟩
      rw [←hw.2.2.2]
      exact (measure w hw.1).2) (escape.comp tendsto_inv₀_nhdsNE_zero) conjMer (conjOrd ▸ jneg)
  have one : meromorphicOrderAt J 0 = ((-1:ℤ):WithTop ℤ) := conjOrd.symm.trans actual
  rw [←meromorphicOrderAt_congr dJ]
  exact meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) one

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_meromorphic_gauss_differential_order_of_height_double_pole
