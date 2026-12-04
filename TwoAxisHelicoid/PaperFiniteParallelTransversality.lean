import TwoAxisHelicoid.PaperSmoothRegularParallelSpin
import TwoAxisHelicoid.PaperTransverseEmbeddedMulticurves

/-! Two actual embedded multicurves admit a simultaneous smooth perturbation
through embedded regular parallels, preserving each individual spin value and
homology class, with no transversality hypothesis on the original curves. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y I J : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Fintype I] [Fintype J]
variable {u : SpinEmbeddedCircle Y} {K : SpinAnnularCollar u.curve.map}

omit [T2Space Y] in
theorem SpinFullNormalCollar.has_parallel_transverse_to_family (h : SpinFullNormalCollar u K) (v : I→SpinEmbeddedCircle Y) :
    ∃ (s : ℝ) (m : s∈Icc (-1:ℝ) 1),∀ i,spinCurvesMutuallyTransverse (h.circle s m).curve.map (v i).curve.map := by
  obtain ⟨F,a,δ,old,pos,dp,equation,band⟩ := h
  let H := fun (i : I) (t : ℝ)=>(K.chart.symm ((v i).curve.map (t:OrientationCircle))).2
  obtain ⟨s,ms,safe⟩ := finite_curves_have_arbitrarily_small_regular_level H 1 one_pos
  have m : s∈Icc (-1:ℝ) 1 := ⟨by linarith [ms.1],ms.2.le⟩
  refine ⟨s,m,fun i r t hit=>?_⟩
  let z := (r:ℂ)+((δ*s:ℝ):ℂ)*Complex.I
  have bound : |z.im|≤δ := by
    simp only [z,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add,abs_mul,abs_of_pos dp,abs_of_pos ms.1]
    simpa using mul_le_mul_of_nonneg_left ms.2.le dp.le
  obtain ⟨dd,iff⟩ := collar_radial_derivative_at_parallel K F dp equation s m (v i).curve.map (v i).curve.smooth r t hit (band _ bound).2
  have mem : ((r:OrientationCircle),s)∈K.chart.source := K.source ⟨mem_univ _,m⟩
  have eq : H i t=s := by
    change (K.chart.symm ((v i).curve.map (t:OrientationCircle))).2=s
    rw [←hit]
    exact congrArg Prod.snd (K.chart.left_inv mem)
  exact iff.mp (safe i t dd eq)

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)

theorem finite_embedded_curves_have_spin_preserving_transverse_parallels
    (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y) (av : spinEmbeddedFamilyApart v) :
    ∃ w : J→SpinEmbeddedCircle Y,spinEmbeddedFamilyApart w ∧ (∀ i j,spinCurvesMutuallyTransverse (u i).curve.map (w j).curve.map) ∧
      (∀ j,(w j).homology=(v j).homology) ∧ ∀ j,(w j).curve.spinValue E μ hμ=(v j).curve.spinValue E μ hμ := by
  obtain ⟨W,op,inc,apart⟩ := finite_disjoint_compacts_have_disjoint_opens _ (fun j=>isCompact_range (v j).curve.map.continuous) av
  choose K inside coll using fun j=>embedded_curve_has_full_normal_collar (v j) (W j) (op j) (inc j)
  choose s m tr using fun j=>(coll j).has_parallel_transverse_to_family u
  let w := fun j=>(coll j).circle (s j) (m j)
  have cover (j : J) : range (w j).curve.map⊆W j := by
    rintro _ ⟨q,rfl⟩
    exact inside j ⟨(q,s j),⟨mem_univ _,m j⟩,rfl⟩
  exact ⟨w,fun j k ne=>(apart ne).mono (cover j) (cover k),fun i j=>(tr j i).swap,
    fun j=>(coll j).parallel_h1 (s j) (m j),fun j=>(coll j).parallel_spin E μ hμ (m j)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_embedded_curves_have_spin_preserving_transverse_parallels
