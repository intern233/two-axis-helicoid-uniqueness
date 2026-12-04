import TwoAxisHelicoid.PaperSpinCorrectionAtPole

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable {p : Y} {d : OpenPartialHomeomorph Y ℂ} {u : ∀ y,E y} (P : SpinDbarPatchCover E) (C : SpinPrincipalCutChart E p d u)
  (n : ℕ) (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0)

/-- Sending a prescribed Laurent principal part to the global smooth Dolbeault
correction source is a linear operation in the principal part. -/
def spinPolarSourceLinear : Module.Dual ℂ (SpinJetSide n) →ₗ[ℂ] spinDbarSmoothData P where
  toFun ell := spinPolarSource P C n ell hd hp h0
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    apply ContinuousMap.ext
    intro y
    change spinDbarPushCoeff (E:=E) p j.val (fun (_ : Unit) z=>spinCutPolarDbar C n (a+b) z) () y.val =
      spinDbarPushCoeff (E:=E) p j.val (fun (_ : Unit) z=>spinCutPolarDbar C n a z) () y.val +
      spinDbarPushCoeff (E:=E) p j.val (fun (_ : Unit) z=>spinCutPolarDbar C n b z) () y.val
    unfold spinDbarPushCoeff
    split_ifs
    · simp only [spinCutPolarDbar,spinPlanePolarCoefficient,spinPrincipalNumerator_add]
      ring
    · simp
  map_smul' r a := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    apply ContinuousMap.ext
    intro y
    change spinDbarPushCoeff (E:=E) p j.val (fun (_ : Unit) z=>spinCutPolarDbar C n (r • a) z) () y.val =
      r*spinDbarPushCoeff (E:=E) p j.val (fun (_ : Unit) z=>spinCutPolarDbar C n a z) () y.val
    unfold spinDbarPushCoeff
    split_ifs
    · simp only [spinCutPolarDbar,spinPlanePolarCoefficient,spinPrincipalNumerator_smul]
      ring
    · simp

section Genuine
variable (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (A : SpinHolomorphicAtlas E μ)

omit [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
/-- Solving the smooth Dolbeault correction realizes the prescribed principal
part by a genuine bounded meromorphic spin section on the entire curve. -/
theorem spinPrincipalRange_of_dbar_solution (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n))
    (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (hp : p∈d.source) (h0 : d p=0) (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z)≠0) :
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ∀ (P : SpinDbarPatchCover E) (C : SpinPrincipalCutChart E p d u),
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p →
      ∀ s : spinAtlasSmoothSections E, spinDbarOriginal E P s=(spinPolarSource P C n ell hd hp h0).val →
      ell ∈ LinearMap.range (spinLaurentPrincipal (boundedSpinPoleJetLinear E μ A p d u n nonzero)) := by
  let := A.fb
  let := A.vb
  let := A.ha
  intro P C hu s sol
  have cp : d.symm 0=p := h0 ▸ d.left_inv hp
  have nu : u p≠0 := cp ▸ nonzero.self_of_nhds
  have reg := spinPolarCorrection_holomorphic_at_center C n ell hd hp h0 P s sol
  obtain ⟨g,hg,gs⟩ := spinLocalHolomorphicQuotient s.val reg hd hp h0 hu nu
  let f := spinPrincipalNumerator n ell
  let F := spinBundlePush (E:=E) p (spinCutPolar C n ell)
  let σ := spinPuncturedRestriction E p (F-s.val)
  have near : ∀ᶠ z in 𝓝[≠] (0:ℂ),σ (d.symm z) = (f z/z^n - g z) • u (d.symm z) := by
    have t := d.open_target.mem_nhds (h0 ▸ d.map_source hp)
    filter_upwards [(spinCutPolar_marked_frame C n ell hp h0).filter_mono nhdsWithin_le_nhds,gs.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝 (0:ℂ),z∈d.target from t).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hf hgs zt ne
    have notp : d.symm z≠p := fun eq=>ne ((d.right_inv zt).symm.trans ((congrArg d eq).trans h0))
    change spinPuncturedRestriction E p (F-s.val) _=_
    rw [spinPuncturedRestriction_off E p _ notp,Pi.sub_apply,show F (d.symm z)=_ from hf,hgs,sub_smul]
  have inD : σ∈boundedPoleSpinSections E μ A p d u n := by
    apply (boundedPoleSpinSections_mem E μ A p d u n σ).2
    refine ⟨spinPuncturedRestriction_at E p _,?_,fun z=>f z-z^n*g z,
      (spinPolePolynomial_analytic n _ 0).sub ((analyticAt_id.pow n).mul hg),?_⟩
    · intro y ne
      apply (spinCorrectedPolar_holomorphic_off C n ell hd hp h0 P s sol y ne).congr_of_eventuallyEq
      filter_upwards [isOpen_compl_singleton.mem_nhds ne] with x hx
      exact congrArg (fun v : E x=>(⟨x,v⟩ : TotalSpace ℂ E)) (spinPuncturedRestriction_off E p _ hx)
    · filter_upwards [near,self_mem_nhdsWithin] with z eq ne
      rw [eq,sub_div,mul_div_cancel_left₀ _ (pow_ne_zero n ne)]
  apply (spinPrincipalRange_iff_prescribed_germ E μ A p d u n nonzero ell).2
  refine ⟨⟨σ,inD⟩,fun z=> -g z,hg.neg,?_⟩
  exact near
end Genuine
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPolarSourceLinear
#print axioms TwoAxisHelicoid.Paper.spinPrincipalRange_of_dbar_solution
