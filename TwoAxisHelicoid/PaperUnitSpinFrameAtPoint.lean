import TwoAxisHelicoid.PaperBoundedSpinSections
import TwoAxisHelicoid.PaperLocalQuadraticRoot
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
private theorem chart_covector_unit {d : OpenPartialHomeomorph Y ℂ}
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (z : ℂ) (hz : z ∈ d.target) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) d (d.symm z) (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) = (1:ℂ) := by
  have c := mfderiv_comp_apply z ((contMDiffAt_of_mem_maximalAtlas hd (d.map_target hz)).mdifferentiableAt (by simp))
      ((contMDiffAt_symm_of_mem_maximalAtlas hd hz).mdifferentiableAt (by simp)) (1:ℂ)
  have germ : (d ∘ d.symm : ℂ → ℂ) =ᶠ[𝓝 z] id :=
    by filter_upwards [d.open_target.mem_nhds hz] with w hw using d.right_inv hw
  have deq := germ.fderiv_eq (𝕜:=ℂ)
  change _ = (1:ℂ)
  rw [← c,mfderiv_eq_fderiv,deq,fderiv_id]
  rfl

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))

/-- Choose a local section of the original spin line whose square evaluates to one
at the chart center. The section is holomorphic in the supplied compatible atlas. -/
theorem spin_frame_square_unit_at_center (A : SpinHolomorphicAtlas E μ)
    (base : ∀ v,(μ v).1=v.1) (onto : Function.Surjective μ)
    (p : Y) (d : OpenPartialHomeomorph Y ℂ) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (hp : p ∈ d.source) (h0 : d p = 0) :
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ∃ u : ∀ y,E y, (∀ᶠ y in 𝓝 p,
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,u x⟩ : TotalSpace ℂ E)) y) ∧
      let W := nativePunctureFormCoefficient (fun y => nativeSpinSquareFiber E μ y (u y)) d
      AnalyticAt ℂ W 0 ∧ W 0 = 1 := by
  let := A.fb
  let := A.vb
  let := A.ha
  have target : (0:ℂ) ∈ d.target := h0 ▸ d.map_source hp
  have center : d.symm 0 = p := h0 ▸ d.left_inv hp
  let K : SurfaceCanonicalFiber p := mfderiv 𝓘(ℂ) 𝓘(ℂ) d p
  obtain ⟨⟨y,v⟩,hv⟩ := onto ⟨p,K⟩
  have yEq : y = p := (base ⟨y,v⟩).symm.trans (congrArg TotalSpace.proj hv)
  subst y
  have vEq : nativeSpinSquareFiber E μ p v = K :=
    congrArg (fun q : SurfaceCotangentTotal (Y:=Y) => (show ℂ →L[ℂ] ℂ from q.2)) hv
  let e := trivializationAt ℂ E p
  have ep : p ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let u := fun y => e.symm y (e ⟨p,v⟩).2
  have up : u p = v := e.symm_apply_apply_mk ep v
  have uh : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,u x⟩ : TotalSpace ℂ E)) y := by
    filter_upwards [e.open_baseSet.mem_nhds ep] with y hy
    apply (e.contMDiffAt_section_iff hy).mpr
    apply (contMDiffAt_const (c:=(e ⟨p,v⟩).2)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hy] with x hx
    have eq := congrArg Prod.snd (e.apply_mk_symm hx (e ⟨p,v⟩).2)
    exact eq
  refine ⟨u,uh,?_,?_⟩
  · apply nativePunctureFormCoefficient_analyticAt _ d hd 0 target
    rw [center]
    have square := (A.criterion u p (uh.mono fun _ h => h.continuousAt)).mp uh.self_of_nhds
    apply square.congr_of_eventuallyEq
    filter_upwards [] with y
    apply TotalSpace.ext
    · exact (base ⟨y,u y⟩).symm
    · rfl
  · unfold nativePunctureFormCoefficient
    change (nativeSpinSquareFiber E μ (d.symm 0) (u (d.symm 0))) _ = 1
    rw [center,up,vEq]
    have val := chart_covector_unit hd 0 target
    change (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) d (d.symm 0)) (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm 0 (1:ℂ)) = 1 at val
    rw [center] at val
    exact val

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_frame_square_unit_at_center
