import TwoAxisHelicoid.PaperWeakGraphHessianFullStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff NormalGraphNorms

theorem graph_height_partition_product {χ θ : ℂ→ℝ} {z : ℂ}
    (sc : DifferentiableAt ℝ χ z) (st : DifferentiableAt ℝ θ z) :
    graphHeightJet (fun x=>χ x*θ x) z =
      χ z • graphHeightJet θ z + (0,θ z • fderiv ℝ χ z) := by
  apply Prod.ext
  · change χ z*θ z=χ z*θ z+0
    simp
  · change fderiv ℝ (fun x=>χ x*θ x) z=χ z • fderiv ℝ θ z+θ z • fderiv ℝ χ z
    exact (sc.hasFDerivAt.mul st.hasFDerivAt).fderiv

/-- The exact partition-derivative term in a local Picone inequality.
It is linear in the derivative of the chart weight, which permits
cancellation after the actual overlap identifications. -/
theorem material_localized_picone_point {χ φ w : ℂ→ℝ} {z : ℂ} (H:GraphHeightHessian)
    (sym:∀ x y,H x y=H y x) (slopes:∀ v:(ℂ→L[ℝ]ℝ),0≤H (0,v) (0,v))
    (sw:DifferentiableAt ℝ w z) (sf:DifferentiableAt ℝ φ z)
    (sc:DifferentiableAt ℝ χ z) (positive:0<w z) (nonneg:0≤χ z) :
    let θ:=fun t=>φ t^2/w t
    H (graphHeightJet w z) (graphHeightJet (fun t=>χ t*θ t) z) ≤
      χ z * H (graphHeightJet φ z) (graphHeightJet φ z) +
      θ z * H (graphHeightJet w z) (0,fderiv ℝ χ z) := by
  intro θ
  have st:DifferentiableAt ℝ θ z:=by
    dsimp [θ]
    fun_prop (disch := exact positive.ne')
  have pic:=graph_hessian_picone_inequality H sym slopes (graphHeightJet φ z) (graphHeightJet w z) positive.ne'
  have localBound : H (graphHeightJet w z) (graphHeightJet θ z) ≤ H (graphHeightJet φ z) (graphHeightJet φ z) := by
    rw [show graphHeightJet θ z=_ from graph_height_quotient_test_jet sf sw positive.ne']
    exact pic
  rw [graph_height_partition_product sc st,
    show ((0,θ z • fderiv ℝ χ z):GraphHeightJetSpace)=θ z • (0,fderiv ℝ χ z) by ext <;> simp,
    map_add,map_smul,map_smul]
  simpa only [smul_eq_mul] using add_le_add (mul_le_mul_of_nonneg_left localBound nonneg) (le_refl (θ z * H (graphHeightJet w z) (0,fderiv ℝ χ z)))

/-- This is a genuine globally smooth compact test in a single original
weak area equation, even when the unlocalized trial crosses that chart. -/
theorem material_localized_quotient_test {U:Set ℂ} (op:IsOpen U)
    {χ φ w:ℂ→ℝ} (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) (sub:tsupport χ ⊆ U)
    (sf:ContDiff ℝ ∞ φ) (sw:ContDiffOn ℝ ∞ w U) (positive:∀ z∈U,0<w z) :
    let ψ:=fun z=>χ z*(φ z^2/w z)
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ⊆U := by
  intro ψ
  have off (z:ℂ) (hz:z∉tsupport χ):ψ z=0:=by simp [ψ,image_eq_zero_of_notMem_tsupport hz]
  have within:tsupport ψ⊆tsupport χ:=by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra outside
    exact hz (off z outside)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,HasCompactSupport.intro cc off,within.trans sub⟩
  intro z
  by_cases inside:z∈tsupport χ
  · exact sc.contDiffAt.mul ((sf.contDiffAt.pow 2).div (sw.contDiffAt (op.mem_nhds (sub inside)))
      (positive _ (sub inside)).ne')
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds inside) (fun t ht=>off t ht))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_localized_picone_point
#print axioms TwoAxisHelicoid.Paper.material_localized_quotient_test
