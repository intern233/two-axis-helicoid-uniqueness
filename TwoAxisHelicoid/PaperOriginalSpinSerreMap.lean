import TwoAxisHelicoid.PaperSpinAnnihilatorOriginalSection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]

/-- The continuous annihilator of the actual smooth Dolbeault range. -/
def spinDbarAnnihilator [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (P : SpinDbarPatchCover E) : Submodule ℂ (spinDbarBanachSections P →L[ℂ] ℂ) where
  carrier := {L | ∀ s : spinAtlasSmoothSections E,L (spinDbarOriginal E P s)=0}
  zero_mem' := by simp
  add_mem' := fun {L M} hl hm s=>by change L _+M _=0;rw [hl,hm,add_zero]
  smul_mem' := fun a {L} hl s=>by change a*L _=0;rw [hl,mul_zero]

variable [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,Module ℝ (E b)] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

theorem originalSpinCurve_dbar_serre_map
    (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ) (A : SpinHolomorphicAtlas E μ) :
    let H := surfaceOriginalSpinH0 E μ hμ
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ∀ P : SpinDbarPatchCover E,∃ T : spinDbarAnnihilator E P →ₗ[ℂ] H,
      (∀ L i y,y∈interior (tsupport (P.weight i)) →
        (T L).val y=(spinDualDensity P i L.val (chartAt ℂ i.val y)/spinDbarFrameSquare E μ i.val (chartAt ℂ i.val y)) • bundleUnitFrame E i.val y) ∧
      (∀ L,T L=0 → ∀ f∈spinDbarSmoothData P,L.val f=0) := by
  intro H
  have build := originalSpinCurve_dbar_annihilator_original_section E μ hμ A
  let := A.fb
  let := A.vb
  let := A.ha
  intro P
  let N := spinDbarAnnihilator E P
  choose T rep using (fun L : N=>build P L.val L.property)
  let J : N →ₗ[ℂ] H := {
    toFun := T
    map_add' := by
      intro L M
      apply Subtype.ext
      funext y
      obtain ⟨i,hi⟩ := spinDbarPatchInteriors_cover P y
      change (T (L+M)).val y=(T L).val y+(T M).val y
      rw [rep (L+M) i y hi,rep L i y hi,rep M i y hi,←add_smul,←add_div]
      congr 2
      unfold spinDualDensity
      change -(L.val _+M.val _) = -L.val _ + -M.val _
      abel
    map_smul' := by
      intro a L
      apply Subtype.ext
      funext y
      obtain ⟨i,hi⟩ := spinDbarPatchInteriors_cover P y
      change (T (a • L)).val y=a • (T L).val y
      rw [rep (a • L) i y hi,rep L i y hi,smul_smul,←mul_div_assoc]
      congr 2
      unfold spinDualDensity
      change -(a*L.val _) = a*(-L.val _)
      ring }
  refine ⟨J,rep,?_⟩
  intro L zero f sf
  rw [originalSpinCurve_dbar_annihilator_density P L.val L.property f sf]
  apply Finset.sum_eq_zero
  intro i _
  apply integral_eq_zero_of_ae
  filter_upwards [] with w
  let c := chartAt ℂ i.val
  let x := spinDbarPlaneSourcePoint P i w
  have hx := P.inside i x.property
  have wt : w.val∈c.target := by obtain ⟨y,hy,eq⟩:=w.property;exact eq ▸ c.map_source (P.inside i hy).1
  have wx : c x.val=w.val := c.right_inv wt
  by_cases z : P.weight i x.val=0
  · rw [spinDbarWeightedSource_eq_input P i f w]
    change ((P.weight i x.val : ℂ)*_)*_=0
    simp [z]
  · have interiorX : x.val∈interior (tsupport (P.weight i)) :=
      interior_mono subset_closure ((P.smooth i).continuous.isOpen_support.interior_eq.symm ▸ z)
    have expr := rep L i x.val interiorX
    have val : (T L).val x.val=0 := congrArg (fun s : H=>s.val x.val) zero
    have nframe := bundleUnitFrame_nonzero E i.val x.val hx.2
    have sn := (smul_eq_zero.mp (expr.symm.trans val)).resolve_right nframe
    have nq := spinDbarFrameSquare_nonzero E μ hμ.2.1 hμ.1 hμ.2.2.1 i.val x.val hx
    have density := (div_eq_zero_iff.mp sn).resolve_right nq
    rw [←wx,density,mul_zero]
    rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dbar_serre_map
