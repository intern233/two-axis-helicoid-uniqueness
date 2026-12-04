import TwoAxisHelicoid.PaperOriginalSpinDbarFredholm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Filter Function Bundle Complex
open scoped Topology Manifold ContDiff

theorem spinDbar_smoothAt {f : ℂ → ℂ} {z : ℂ} (s : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (spinDbar f) z := by
  have ev (v : ℂ) := (s.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=v))
  exact ((ev 1).add (contDiffAt_const.mul (ev I))).div_const _

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
private theorem spinAtlas_near_coord (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    ∀ᶠ z in 𝓝 ((chartAt ℂ p) y),(chartAt ℂ p).symm z ∈ (trivializationAt ℂ E p).baseSet := by
  have h := (chartAt ℂ p).continuousAt_symm ((chartAt ℂ p).map_source hp.1)
  exact h.eventually ((trivializationAt ℂ E p).open_baseSet.mem_nhds (by rw [(chartAt ℂ p).left_inv hp.1];exact hp.2))

theorem spinBundleCoord_add (s t : ∀ y,E y) (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    bundleSectionLocalCoefficient E (s+t) p p =ᶠ[𝓝 ((chartAt ℂ p) y)]
      (bundleSectionLocalCoefficient E s p p + bundleSectionLocalCoefficient E t p p) := by
  filter_upwards [spinAtlas_near_coord E p y hp] with z hz
  exact ((trivializationAt ℂ E p).linear ℂ hz).map_add _ _

theorem spinBundleCoord_smul (a : ℂ) (s : ∀ y,E y) (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    bundleSectionLocalCoefficient E (a • s) p p =ᶠ[𝓝 ((chartAt ℂ p) y)]
      (fun z=>a*bundleSectionLocalCoefficient E s p p z) := by
  filter_upwards [spinAtlas_near_coord E p y hp] with z hz
  exact ((trivializationAt ℂ E p).linear ℂ hz).map_smul _ _

private theorem spinBundleCoord_zero (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    bundleSectionLocalCoefficient E 0 p p =ᶠ[𝓝 ((chartAt ℂ p) y)] (fun _=>0) := by
  filter_upwards [spinAtlas_near_coord E p y hp] with z hz
  exact ((trivializationAt ℂ E p).linear ℂ hz).map_zero

/-- Smooth sections of the original bundle in its original finite-dimensional
smooth charts. No auxiliary Hermitian metric or distributional space is used. -/
def spinAtlasSmoothSections : Submodule ℂ ((y : Y) → E y) where
  carrier := {s | ∀ p y,y∈spinLocalChartDomain E p → ContDiffAt ℝ ∞ (bundleSectionLocalCoefficient E s p p) (chartAt ℂ p y)}
  zero_mem' := fun p y hp=>contDiffAt_const.congr_of_eventuallyEq (spinBundleCoord_zero E p y hp)
  add_mem' := fun {s t} hs ht p y hp=>((hs p y hp).add (ht p y hp)).congr_of_eventuallyEq (spinBundleCoord_add E s t p y hp)
  smul_mem' := fun a {s} hs p y hp=>(contDiffAt_const.mul (hs p y hp)).congr_of_eventuallyEq (spinBundleCoord_smul E a s p y hp)

variable [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

private theorem spinDbarOriginal_smooth_overlap (s : spinAtlasSmoothSections E) (p q y : Y)
    (hp : y∈spinLocalChartDomain E p) (hq : y∈spinLocalChartDomain E q) :
    spinDbar (bundleSectionLocalCoefficient E s.val p p) ((chartAt ℂ p) y) =
    spinDbarCoefficientTransition E p q y * spinDbar (bundleSectionLocalCoefficient E s.val q q) ((chartAt ℂ q) y) := by
  let c := chartAt ℂ p
  let d := chartAt ℂ q
  have com : (c.symm.trans d) (c y) = d y := congrArg d (c.left_inv hp.1)
  have der := (s.property q y hq).differentiableAt (by simp)
  have law := originalSpinAtlas_dbar_overlap E s.val p q (c y) (c.map_source hp.1)
    (by rwa [c.left_inv hp.1]) (by rwa [c.left_inv hp.1]) (com ▸ der)
  change spinDbar _ _=spinDbarCoefficientTransition E p q y * spinDbar _ ((c.symm.trans d) (c y)) at law
  rwa [com] at law

private def spinDbarOriginalValue (s : spinAtlasSmoothSections E) : spinDbarBanachSections P := by
  let arr (i : P.points) : C(SpinDbarPatch P i,ℂ) := ⟨fun x=>spinDbar (bundleSectionLocalCoefficient E s.val i.val i.val) ((chartAt ℂ i.val) x.val),by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx := P.inside i x.property
    exact ((spinDbar_smoothAt (s.property i.val x.val hx)).continuousAt.comp
      ((chartAt ℂ i.val).continuousAt hx.1)).comp continuous_subtype_val.continuousAt⟩
  exact ⟨arr,fun i j y hi hj=>spinDbarOriginal_smooth_overlap E s i.val j.val y (P.inside i hi) (P.inside j hj)⟩

/-- The Dolbeault differential of actual smooth bundle sections, valued in the
complete space of compatible continuous line-valued (0,1)-coefficients. -/
def spinDbarOriginal : spinAtlasSmoothSections E →ₗ[ℂ] spinDbarBanachSections P where
  toFun := spinDbarOriginalValue E P
  map_add' s t := by
    apply Subtype.ext
    funext i
    apply ContinuousMap.ext
    intro x
    let p := i.val
    let z := (chartAt ℂ p) x.val
    let f := bundleSectionLocalCoefficient E s.val p p
    let g := bundleSectionLocalCoefficient E t.val p p
    have hx := P.inside i x.property
    have eq := (spinBundleCoord_add E s.val t.val p x.val hx).fderiv_eq (𝕜:=ℝ)
    have ff := (s.property p x.val hx).differentiableAt (by simp)
    have gg := (t.property p x.val hx).differentiableAt (by simp)
    change spinDbar (bundleSectionLocalCoefficient E (s.val+t.val) p p) z = spinDbar f z + spinDbar g z
    unfold spinDbar
    rw [eq,fderiv_add ff gg]
    simp only [add_apply]
    ring
  map_smul' a s := by
    apply Subtype.ext
    funext i
    apply ContinuousMap.ext
    intro x
    let p := i.val
    let z := (chartAt ℂ p) x.val
    let f := bundleSectionLocalCoefficient E s.val p p
    have hx := P.inside i x.property
    have eq := (spinBundleCoord_smul E a s.val p x.val hx).fderiv_eq (𝕜:=ℝ)
    have ff := (s.property p x.val hx).differentiableAt (by simp)
    have prod := spinDbar_product (f:=fun _=>a) (g:=f) (z:=z) (differentiableAt_const _) ff
    have zc : spinDbar (fun _ : ℂ=>a) z=0 := by simp [spinDbar]
    rw [zc,mul_zero,add_zero] at prod
    change spinDbar (bundleSectionLocalCoefficient E (a • s.val) p p) z = a*spinDbar f z
    exact (congrArg (fun T : ℂ →L[ℝ] ℂ=>(T 1+I*T I)/2) eq).trans prod

theorem spinDbarOriginal_read (s : spinAtlasSmoothSections E) (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    spinDbarRead P (spinDbarOriginal E P s) p y =
      spinDbar (bundleSectionLocalCoefficient E s.val p p) ((chartAt ℂ p) y) := by
  obtain ⟨i,hi⟩ := spinDbarPatchInteriors_cover P y
  have inK := interior_subset hi
  rw [spinDbarRead_eq P _ p y hp i inK]
  exact (spinDbarOriginal_smooth_overlap E s p i.val y hp (P.inside i inK)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarOriginal
#print axioms TwoAxisHelicoid.Paper.spinDbarOriginal_read
