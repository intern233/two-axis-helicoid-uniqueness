import TwoAxisHelicoid.PaperSpinChartSquareCoefficients
import TwoAxisHelicoid.PaperActualCompactSpinSectionDimension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,Module ℝ (E b)] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

/-- Every continuous Dolbeault annihilator of the actual smooth spin line has
local coefficient densities given by a single original global holomorphic
spinor and the prescribed square map. This is the spin self-duality step;
no cohomological duality, dimension identity or residue realization is assumed. -/
theorem originalSpinCurve_dbar_annihilator_original_section
    (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ) (A : SpinHolomorphicAtlas E μ) :
    let H := surfaceOriginalSpinH0 E μ hμ
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ∀ (P : SpinDbarPatchCover E) (L : spinDbarBanachSections P →L[ℂ] ℂ),
      (∀ s : spinAtlasSmoothSections E,L (spinDbarOriginal E P s)=0) →
      ∃ S : H,∀ (i : P.points) (y : Y), y∈interior (tsupport (P.weight i)) →
        S.val y=(spinDualDensity P i L (chartAt ℂ i.val y)/spinDbarFrameSquare E μ i.val (chartAt ℂ i.val y)) • bundleUnitFrame E i.val y := by
  intro H
  have H_eq : H=spinAtlasH0Range E μ A := surfaceOriginalSpinH0_eq_range E μ hμ A
  let := A.fb
  let := A.vb
  let := A.ha
  intro P L ann
  let q (i : P.points) := spinDbarFrameSquare E μ i.val
  let η (i : P.points) := spinDualDensity P i L
  let coeff (i : P.points) (z : ℂ) := η i z / q i z
  let frame (i : P.points) := bundleUnitFrame E i.val
  let raw (i : P.points) (y : Y) := coeff i (chartAt ℂ i.val y) • frame i y
  have nz (i : P.points) (y : Y) (hy : y∈spinLocalChartDomain E i.val) : q i (chartAt ℂ i.val y)≠0 :=
    spinDbarFrameSquare_nonzero E μ hμ.2.1 hμ.1 hμ.2.2.1 i.val y hy
  have compat (i j : P.points) (y : Y) (yi : y∈interior (tsupport (P.weight i))) (yj : y∈interior (tsupport (P.weight j))) :
      raw i y = raw j y := by
    let c := chartAt ℂ i.val
    let d := chartAt ℂ j.val
    let a := bundleSectionLocalCoefficient E (frame j) i.val i.val (c y)
    let u := deriv (c.symm.trans d) (c y)
    have hi := P.inside i (interior_subset yi)
    have hj := P.inside j (interior_subset yj)
    have den := originalSpinCurve_dual_holomorphic_transition P i j L ann y ⟨yi,yj⟩
    change η i (c y)*a = u*η j (d y) at den
    have square := spinDbarFrameSquare_transition E μ hμ.2.1 i.val j.val y hi hj
    change q j (d y)*u=a^2*q i (c y) at square
    have base := spinFrameUnit_rep E (frame j) i.val y hi
    change frame j y = a • frame i y at base
    have na : a≠0 := fun z=> (bundleUnitFrame_nonzero E j.val y hj.2) (base.trans (by simp [z]))
    have scalar : coeff i (c y) = coeff j (d y)*a := by
      change η i (c y)/q i (c y)=η j (d y)/q j (d y)*a
      have ni : q i (c y)≠0 := nz i y hi
      have nj : q j (d y)≠0 := nz j y hj
      field_simp [ni,nj]
      apply mul_left_cancel₀ na
      linear_combination q j (d y)*den + η j (d y)*square
    change coeff i (c y) • frame i y=coeff j (d y) • frame j y
    rw [base,smul_smul,scalar]
  let s (y : Y) := raw (spinDbarPatchInteriors_cover P y).choose y
  have eq (i : P.points) (y : Y) (hy : y∈interior (tsupport (P.weight i))) : s y=raw i y :=
    compat _ i y (spinDbarPatchInteriors_cover P y).choose_spec hy
  have holo : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,s y⟩ : TotalSpace ℂ E)) := by
    intro y
    obtain ⟨i,hi⟩ := spinDbarPatchInteriors_cover P y
    let c := chartAt ℂ i.val
    let e := trivializationAt ℂ E i.val
    have yi := P.inside i (interior_subset hi)
    have frameA := spinDbarFrameSquare_analytic E μ hμ.1 A.criterion i.val y yi
    have ac := spinDualDensity_holomorphic P i L (c y) (P.cutoff_one i _ (mem_image_of_mem c (interior_subset hi)))
    have hol : AnalyticAt ℂ (coeff i) (c y) := ac.div frameA (nz i y yi)
    have coordinate := hol.contDiffAt.contMDiffAt.comp y
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) i.val) yi.1)
    apply (e.contMDiffAt_section_iff yi.2).2
    apply coordinate.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hi] with x hx
    have xi := P.inside i (interior_subset hx)
    let B := e.linearEquivAt ℂ x xi.2
    change B (s x)=coeff i (c x)
    rw [eq i x hx]
    change B (coeff i (c x) • B.symm 1)=_
    rw [map_smul,B.apply_symm_apply]
    exact mul_one _
  let s' : ContMDiffSection 𝓘(ℂ) ℂ ω E := ⟨s,holo⟩
  have hs : s∈H := H_eq ▸ (show s∈spinAtlasH0Range E μ A from ⟨s',rfl⟩)
  exact ⟨⟨s,hs⟩,eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dbar_annihilator_original_section
