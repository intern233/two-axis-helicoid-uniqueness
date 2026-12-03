import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding
import TwoAxisHelicoid.PaperQuadraticSmoothSectionModel

/-! Smooth lifts of tangent fields for the spin square of a Riemann surface. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {W H M : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ W H} [TopologicalSpace M] [ChartedSpace H M]

/-- The intrinsic pairing of a complex cotangent field and a complex tangent field is a smooth
complex-valued function of a real parameter, including when the parameter crosses a seam. -/
theorem surface_cotangent_tangent_pair_smoothAt
    {γ : M → Y} {η : ∀ x, SurfaceCanonicalFiber (γ x)}
    {v : ∀ x, TangentSpace 𝓘(ℂ) (γ x)} {x : M}
    (hη : ContMDiffAt IM (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun t => (⟨γ t, η t⟩ : SurfaceCotangentTotal (Y:=Y))) x)
    (hv : ContMDiffAt IM (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun t => (⟨γ t, v t⟩ : TangentBundle 𝓘(ℂ) Y)) x) :
    ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ (fun t => η t (v t)) x := by
  let k := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y:=Y)) (γ x)
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) (γ x)
  let c := fun t => (k ⟨γ t, η t⟩).2 (1 : ℂ)
  let a := fun t => (e ⟨γ t, v t⟩).2
  have hc : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ c x :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x
      (Bundle.contMDiffAt_totalSpace.mp hη).2
  have ha : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ a x := (Bundle.contMDiffAt_totalSpace.mp hv).2
  have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  apply (hm.contMDiff.contMDiffAt.comp x (ha.prodMk_space hc)).congr_of_eventuallyEq
  filter_upwards [(Bundle.contMDiffAt_totalSpace.mp hv).1.continuousAt
    ((chartAt ℂ (γ x)).open_source.mem_nhds (mem_chart_source ℂ (γ x)))] with t ht
  calc
    η t (v t) = (k ⟨γ t, η t⟩).2 (a t) := (cotangent_tangent_triv_apply ht (η t) (v t)).symm
    _ = a t * c t := by
      have h := ((k ⟨γ t, η t⟩).2).map_smul (a t) (1 : ℂ)
      simpa only [smul_eq_mul, mul_one] using h

theorem surface_cotangent_tangent_pair_continuousAt
    {γ : M → Y} {η : ∀ x, SurfaceCanonicalFiber (γ x)}
    {v : ∀ x, TangentSpace 𝓘(ℂ) (γ x)} {x : M}
    (hη : ContinuousAt (fun t => (⟨γ t, η t⟩ : SurfaceCotangentTotal (Y:=Y))) x)
    (hv : ContinuousAt (fun t => (⟨γ t, v t⟩ : TangentBundle 𝓘(ℂ) Y)) x) :
    ContinuousAt (fun t => η t (v t)) x := by
  let k := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y:=Y)) (γ x)
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) (γ x)
  let c : M → ℂ := fun t => (k ⟨γ t, η t⟩).2 (1 : ℂ)
  let a : M → ℂ := fun t => (e ⟨γ t, v t⟩).2
  have hc : ContinuousAt c x :=
    by
      have hk : ContinuousAt (fun t => (k ⟨γ t, η t⟩).2) x :=
        ((FiberBundle.continuousAt_totalSpace _ _).mp hη).2
      exact hk.clm_apply continuousAt_const
  have ha : ContinuousAt a x := ((FiberBundle.continuousAt_totalSpace _ _).mp hv).2
  apply (ha.mul hc).congr_of_eventuallyEq
  filter_upwards [((FiberBundle.continuousAt_totalSpace _ _).mp hv).1
    ((chartAt ℂ (γ x)).open_source.mem_nhds (mem_chart_source ℂ (γ x)))] with t ht
  calc
    η t (v t) = (k ⟨γ t, η t⟩).2 (a t) := (cotangent_tangent_triv_apply ht (η t) (v t)).symm
    _ = a t * c t := by
      have h := ((k ⟨γ t, η t⟩).2).map_smul (a t) (1 : ℂ)
      simpa only [smul_eq_mul, mul_one] using h


variable (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))

/-- A continuous normalized spin lift of a smooth tangent field is automatically smooth. -/
theorem surface_normalized_spin_lift_smoothAt
    (hμ : IsSurfaceSpinSquare E μ)
    {γ : M → Y} {v : ∀ t, TangentSpace 𝓘(ℂ) (γ t)} {s : ∀ t, E (γ t)} {x : M}
    (hv : ContMDiffAt IM (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun t => (⟨γ t, v t⟩ : TangentBundle 𝓘(ℂ) Y)) x)
    (hs : ContinuousAt (fun t => (⟨γ t, s t⟩ : Bundle.TotalSpace ℂ E)) x)
    (hnorm : ∀ᶠ t in 𝓝 x, (μ ⟨γ t, s t⟩).2 (v t) = 1) :
    ContMDiffAt IM (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun t => (⟨γ t, s t⟩ : Bundle.TotalSpace ℂ E)) x := by
  let q := γ x
  let e := trivializationAt ℂ E q
  let f := fun t => (e ⟨γ t, s t⟩).2
  let r := fun t => (⟨γ t, bundleUnitFrame E q (γ t)⟩ : Bundle.TotalSpace ℂ E)
  let c := fun t => (μ (r t)).2 (v t)
  have he : q ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E q
  have hγ : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ γ x := (Bundle.contMDiffAt_totalSpace.mp hv).1
  have hr : ContMDiffAt IM (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ r x :=
    (bundleUnitFrame_smooth E q q he).comp x hγ
  have hη : ContMDiffAt IM (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun t => (⟨γ t, (μ (r t)).2⟩ : SurfaceCotangentTotal (Y:=Y))) x := by
    apply ((hμ.2.2.2 (r x)).comp x hr).congr_of_eventuallyEq
    filter_upwards with t
    exact Bundle.TotalSpace.ext (hμ.1 (r t)).symm (heq_of_eq rfl)
  have hc : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ c x :=
    surface_cotangent_tangent_pair_smoothAt (γ := γ) (η := fun t => (μ (r t)).2) (v := v) hη hv
  have hf : ContinuousAt f x := ((e.continuousAt (e.mem_source.mpr he)).comp hs).snd
  have hprod : ∀ᶠ t in 𝓝 x, f t ^ 2 * c t = 1 := by
    filter_upwards [hγ.continuousAt (e.open_baseSet.mem_nhds he), hnorm] with t ht htn
    have hscoord : f t • bundleUnitFrame E q (γ t) = s t := by
      let A := e.continuousLinearEquivAt ℂ (γ t) ht
      apply A.injective
      rw [map_smul]
      change f t * (A (A.symm 1)) = f t
      rw [A.apply_symm_apply, mul_one]
    have heq := hμ.2.1 (γ t) (f t) (bundleUnitFrame E q (γ t))
    rw [hscoord] at heq
    have hvv := congrArg (fun L : ℂ →L[ℂ] ℂ => L (v t)) heq
    exact hvv.symm.trans htn
  have hfx : f x ≠ 0 := by
    intro h
    have h' := hprod.self_of_nhds
    simp [h] at h'
  have hcx : c x ≠ 0 := by
    intro h
    have h' := hprod.self_of_nhds
    simp [h] at h'
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hγ, continuous_square_contMDiffAt IM hf hfx ?_⟩
  have hinv : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ (fun t => (c t)⁻¹) x :=
    (show ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (c x) from contDiffAt_id.inv hcx).contMDiffAt.comp x hc
  apply hinv.congr_of_eventuallyEq
  filter_upwards [hprod, hc.continuousAt.eventually_ne hcx] with t ht hn
  exact (eq_div_iff hn).2 ht |>.trans (one_div _)

/-- Normalize a section whose spin-square pairing is positive with the prescribed field. The
normalization is pointwise, so the normalized lift is closed whenever the given section is. -/
def surfaceSpinNormalizedPositiveSection {P : Type*}
    (γ : P → Y) (v : ∀ t, TangentSpace 𝓘(ℂ) (γ t)) (s : ∀ t, E (γ t))
    (t : P) : E (γ t) :=
  Complex.sqrt (((μ ⟨γ t, s t⟩).2 (v t))⁻¹) • s t

theorem surfaceSpinNormalizedPositiveSection_smooth
    (hμ : IsSurfaceSpinSquare E μ)
    {γ : M → Y} {v : ∀ t, TangentSpace 𝓘(ℂ) (γ t)} {s : ∀ t, E (γ t)}
    (hv : ContMDiff IM (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun t => (⟨γ t, v t⟩ : TangentBundle 𝓘(ℂ) Y)))
    (hs : Continuous (fun t => (⟨γ t, s t⟩ : Bundle.TotalSpace ℂ E)))
    (hpos : ∀ t, ∃ r : ℝ, 0 < r ∧ (μ ⟨γ t, s t⟩).2 (v t) = (r : ℂ)) :
    let r := surfaceSpinNormalizedPositiveSection E μ γ v s
    ContMDiff IM (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun t => (⟨γ t, r t⟩ : Bundle.TotalSpace ℂ E)) ∧
      ∀ t, (μ ⟨γ t, r t⟩).2 (v t) = 1 := by
  intro r
  let p : M → ℂ := fun t => (μ ⟨γ t, s t⟩).2 (v t)
  have hp : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro x
    have hη : ContinuousAt (fun t => (⟨γ t, (μ ⟨γ t, s t⟩).2⟩ :
        SurfaceCotangentTotal (Y:=Y))) x := by
      apply (hμ.2.2.2.continuous.comp hs).continuousAt.congr_of_eventuallyEq
      filter_upwards with t
      exact Bundle.TotalSpace.ext (hμ.1 ⟨γ t, s t⟩).symm (heq_of_eq rfl)
    exact surface_cotangent_tangent_pair_continuousAt (γ:=γ) (v:=v)
      (η:=fun t => (μ ⟨γ t, s t⟩).2) hη (hv x).continuousAt
  have hpn (t : M) : p t ≠ 0 := by
    obtain ⟨a,ha,h⟩ := hpos t
    exact (show p t = (a:ℂ) from h) ▸ (Complex.ofReal_ne_zero.mpr ha.ne')
  have hnorm (t : M) : (μ ⟨γ t, r t⟩).2 (v t) = 1 := by
    change (show ℂ →L[ℂ] ℂ from (μ ⟨γ t, Complex.sqrt ((p t)⁻¹) • s t⟩).2) (show ℂ from v t) = 1
    rw [hμ.2.1]
    change (Complex.sqrt ((p t)⁻¹)) ^ 2 * p t = 1
    rw [complex_sqrt_square, inv_mul_cancel₀ (hpn t)]
  refine ⟨fun x => surface_normalized_spin_lift_smoothAt E μ hμ (hv x) ?_
    (Filter.Eventually.of_forall hnorm), hnorm⟩
  have hsl : (p x)⁻¹ ∈ Complex.slitPlane := by
    obtain ⟨a,ha,h⟩ := hpos x
    rw [show p x = (a : ℂ) from h, ← Complex.ofReal_inv]
    exact Or.inl (by simpa using inv_pos.mpr ha)
  have hroot : ContinuousAt (fun t : M => Complex.sqrt ((p t)⁻¹)) x := (Complex.continuousOn_sqrt.continuousAt (Complex.isOpen_slitPlane.mem_nhds hsl)).comp
    (f:=fun t : M => (p t)⁻¹) ((hp.continuousAt (x:=x)).inv₀ (hpn x))
  exact (complexLineScale_continuous E).continuousAt.comp (hroot.prodMk hs.continuousAt)

private theorem smoothSpin_circle_rep (z : OrientationCircle) :
    ∃ s : unitInterval, (s.1 : OrientationCircle) = z := by
  let a := AddCircle.equivIco (1 : ℝ) 0 z
  exact ⟨⟨a.1, a.2.1, by simpa using a.2.2.le⟩, AddCircle.coe_equivIco⟩

private theorem smoothSpin_periodic_eq {X : Type*} {F : ℝ → X}
    (hF : Function.Periodic F 1) {s t : ℝ} (h : (s : OrientationCircle) = (t : OrientationCircle)) :
    F s = F t := by
  have he : ((s-t : ℝ) : OrientationCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 he
  have hx : t + n • (1:ℝ) = s := by rw [hn]; abel
  exact hx ▸ (hF.zsmul n t)

/-- A closed interval-valued path is a single continuous map of the parameter circle. -/
private theorem smoothSpin_interval_descend {X : Type*} [TopologicalSpace X]
    (g : C(unitInterval,X)) (he : g 1 = g 0) :
    ∃ G : C(OrientationCircle,X), ∀ t : unitInterval, G (t.1 : OrientationCircle) = g t := by
  let F : ℝ → X := fun t => g (Set.projIcc 0 1 (by norm_num) t)
  have hF : Continuous F := g.continuous.comp continuous_projIcc
  have hs (t : unitInterval) : F t.1 = g t := by
    simp [F, Set.projIcc_of_mem zero_le_one t.2]
  have h01 : F 0 = F 1 := (hs 0).trans (he.symm.trans (hs 1).symm)
  let G : C(OrientationCircle,X) := ⟨AddCircle.liftIco 1 0 F,
    AddCircle.liftIco_zero_continuous h01 hF.continuousOn⟩
  refine ⟨G, fun t => ?_⟩
  rcases lt_or_eq_of_le t.2.2 with ht | ht
  · exact (AddCircle.liftIco_zero_coe_apply ⟨t.2.1,ht⟩).trans (hs t)
  · have ht' : t = 1 := Subtype.ext ht
    subst t
    change G ((1 : ℝ) : OrientationCircle) = g 1
    rw [AddCircle.coe_period, he]
    exact (AddCircle.liftIco_zero_coe_apply (f:=F) ⟨le_rfl,zero_lt_one⟩).trans (hs 0)
private theorem smoothSpin_tangent_triv_velocity
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    {y₀ : Y} {t : ℝ} (ht : u (t : OrientationCircle) ∈ (chartAt ℂ y₀).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y₀
      (⟨u (t : OrientationCircle), surfaceCurveVelocity u t⟩ : TangentBundle 𝓘(ℂ) Y)).2 =
    deriv (fun r : ℝ => chartAt ℂ y₀ (u (r : OrientationCircle))) t := by
  let y := u (t : OrientationCircle)
  let c₀ := chartAt ℂ y₀
  let cy := chartAt ℂ y
  let g : ℂ → ℂ := c₀ ∘ cy.symm
  let f : ℝ → ℂ := fun r => cy (u (r : OrientationCircle))
  have hf_cd : ContDiffAt ℝ 1 f t := (contMDiffAt_iff_target.mp (smooth t)).2.contDiffAt
  have hf : HasDerivAt f (surfaceCurveVelocity u t) t :=
    (hf_cd.differentiableAt (by simp)).hasDerivAt
  have hg_cd : ContDiffAt ℂ ω g (f t) := chart_transition_holomorphic_at ht
  have hg_fd : HasFDerivAt g (fderiv ℂ g (f t)) (f t) :=
    (hg_cd.differentiableAt (by simp)).hasFDerivAt
  have hcomp_fd := (hg_fd.restrictScalars ℝ).comp t hf.hasFDerivAt
  have hcomp_d : HasDerivAt (g ∘ f) (fderiv ℂ g (f t) (surfaceCurveVelocity u t)) t := by
    convert hcomp_fd.hasDerivAt using 1
    simp
  have hev : (fun r : ℝ => c₀ (u (r : OrientationCircle))) =ᶠ[𝓝 t] (g ∘ f) := by
    have hsrc : ∀ᶠ r : ℝ in 𝓝 t, u (r : OrientationCircle) ∈ cy.source :=
      smooth.continuous.continuousAt (cy.open_source.mem_nhds (mem_chart_source ℂ y))
    filter_upwards [hsrc] with r hr
    change c₀ (u (r : OrientationCircle)) = c₀ (cy.symm (cy (u (r : OrientationCircle))))
    rw [cy.left_inv hr]
  have hd_eq : deriv (fun r : ℝ => c₀ (u (r : OrientationCircle))) t =
      fderiv ℂ g (f t) (surfaceCurveVelocity u t) :=
    (hcomp_d.congr_of_eventuallyEq hev).deriv
  rw [hd_eq]
  change (tangentBundleCore 𝓘(ℂ) Y).coordChange (achart ℂ y) (achart ℂ y₀) y
      (surfaceCurveVelocity u t) = fderiv ℂ g (f t) (surfaceCurveVelocity u t)
  simp [tangentBundleCore, g, f, c₀, cy, fderivWithin_univ]
  exact Or.inl rfl

/-- Smoothness of the genuine velocity and its scalar twists on the full real parameter line. -/
theorem surfaceSpin_velocity_times_smooth_scalar (u : C(OrientationCircle,Y))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => u (t : OrientationCircle)))
    (α : ℝ → ℂ) (hα : ContDiff ℝ ∞ α) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (fun t : ℝ =>
      (⟨u (t : OrientationCircle), α t * surfaceCurveVelocity u t⟩ : TangentBundle 𝓘(ℂ) Y)) := by
  intro x
  let q := u (x : OrientationCircle)
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q
  let c := chartAt ℂ q
  let z := fun t : ℝ => c (u (t : OrientationCircle))
  have hz : ContDiffAt ℝ ∞ z x := (contMDiffAt_iff_target.mp (hu x)).2.contDiffAt
  have hd : ContDiffAt ℝ ∞ (deriv z) x := hz.derivWithin (by simp)
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hu x, ((hα.contDiffAt.mul hd).contMDiffAt).congr_of_eventuallyEq ?_⟩
  filter_upwards [hu.continuous.continuousAt (x:=x)
    (c.open_source.mem_nhds (mem_chart_source ℂ q))] with t ht
  have hlinear := (e.linear ℂ ht).map_smul (α t) (surfaceCurveVelocity u t)
  change (e ⟨u (t : OrientationCircle), α t * surfaceCurveVelocity u t⟩).2 = α t * deriv z t
  exact hlinear.trans (congrArg (fun b : ℂ => α t * b)
    (smoothSpin_tangent_triv_velocity u (hu.of_le (by simp)) ht))

/-- In the trivial-monodromy case use velocity. In the other case one full tangent rotation and
a spin half-turn close both fields, with paired value exactly one. -/
private theorem smoothSpin_normalized_interval_twist
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    (hμ : IsSurfaceSpinSquare E μ) (u : C(OrientationCircle,Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t, surfaceCurveVelocity u t ≠ 0) :
    ∃ (a : ℝ → ℂ) (g : C(unitInterval, Bundle.TotalSpace ℂ E)),
      ContDiff ℝ ∞ a ∧ Function.Periodic a 1 ∧ (∀ t, a t ≠ 0) ∧
      (∀ s, (g s).1 = u (s.1 : OrientationCircle)) ∧ g 1 = g 0 ∧
      ∀ s, (show ℂ →L[ℂ] ℂ from (μ (g s)).2) (a s.1 * surfaceCurveVelocity u s.1) = 1 := by
  obtain ⟨g₀, hg₀_base, hg₀_one⟩ := surfaceCurve_exists_velocity_spin_root E μ hμ u smooth regular
  have hbase01 : (g₀ 1).1 = (g₀ 0).1 := by
    rw [hg₀_base 1, hg₀_base 0]
    congr 1
    change ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle)
    simp [AddCircle.coe_period]
  have hv01 : surfaceCurveVelocity u 1 = surfaceCurveVelocity u 0 := by
    simpa using surfaceCurveVelocity_periodic u 0
  by_cases hclosed : g₀ 1 = g₀ 0
  · exact ⟨fun _ => 1, g₀, contDiff_const, fun _ => rfl, fun _ => one_ne_zero,
      hg₀_base,hclosed, fun s => by simpa using hg₀_one s⟩
  · have hsame_sq : μ (g₀ 1) = μ (g₀ 0) := by
      refine Bundle.TotalSpace.ext ((hμ.1 (g₀ 1)).trans (hbase01.trans (hμ.1 (g₀ 0)).symm)) (heq_of_eq ?_)
      apply ContinuousLinearMap.ext
      intro w
      let w' : ℂ := w
      have h1 : (show ℂ →L[ℂ] ℂ from (μ (g₀ 1)).2) (surfaceCurveVelocity u 1) = 1 := hg₀_one 1
      have h0 : (show ℂ →L[ℂ] ℂ from (μ (g₀ 0)).2) (surfaceCurveVelocity u 0) = 1 := hg₀_one 0
      rw [hv01] at h1
      have hw : w' = (w' / surfaceCurveVelocity u 0) • surfaceCurveVelocity u 0 := by
        simp [div_mul_cancel₀ w' (regular 0)]
      change (show ℂ →L[ℂ] ℂ from (μ (g₀ 1)).2) w' = (show ℂ →L[ℂ] ℂ from (μ (g₀ 0)).2) w'
      conv_lhs => rw [hw, map_smul]
      conv_rhs => rw [hw, map_smul]
      rw [h1, h0]
    let α : C(unitInterval, ℂ) :=
      ⟨fun s => Complex.exp (-((2 * Real.pi * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
    let β : C(unitInterval, ℂ) :=
      ⟨fun s => Complex.exp (((Real.pi * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
    let g : C(unitInterval, Bundle.TotalSpace ℂ E) :=
      ⟨fun s => complexLineScale E (β s, g₀ s),
        (complexLineScale_continuous E).comp (β.continuous.prodMk g₀.continuous)⟩
    have hβ0 : β 0 = 1 := by simp [β]
    have hβ1 : β 1 = -1 := by
      change Complex.exp (((Real.pi * 1 : ℝ) : ℂ) * I) = -1
      rw [mul_one, Complex.exp_pi_mul_I]
    have hβsq_α (s : unitInterval) : β s ^ 2 * α s = 1 := by
      change Complex.exp (((Real.pi * s.1 : ℝ) : ℂ) * I) ^ 2 *
        Complex.exp (-((2 * Real.pi * s.1 : ℝ) : ℂ) * I) = 1
      rw [sq, ← Complex.exp_add, ← Complex.exp_add]
      have h0 : ((Real.pi * s.1 : ℝ) : ℂ) * I + ((Real.pi * s.1 : ℝ) : ℂ) * I +
          -((2 * Real.pi * s.1 : ℝ) : ℂ) * I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    have hg_closed : g 1 = g 0 := by
      cases h1 : g₀ 1 with
      | mk b₁ w₁ =>
        cases h0 : g₀ 0 with
        | mk b₀ w₀ =>
          have hbeq : b₁ = b₀ := by simpa [h1, h0] using hbase01
          subst hbeq
          have hne_w : w₁ ≠ w₀ := fun hw => hclosed (by rw [h1, h0, hw])
          have hμ_fib : (show ℂ →L[ℂ] ℂ from (μ ⟨b₁, w₁⟩).2) = (show ℂ →L[ℂ] ℂ from (μ ⟨b₁, w₀⟩).2) := by
            rw [← h1, ← h0]
            exact congrArg (fun z : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from z.2)) hsame_sq
          let Q₁ : Bundle.TotalSpace ℂ E → ℂ := fun z =>
            (show ℂ →L[ℂ] ℂ from (μ z).2) (1 : ℂ)
          have hQ1_hom : ∀ (b : Y) (a : ℂ) (w : E b), Q₁ ⟨b, a • w⟩ = a ^ 2 * Q₁ ⟨b, w⟩ := by
            intro b a w
            change (show ℂ →L[ℂ] ℂ from (μ ⟨b, a • w⟩).2) 1 =
              a ^ 2 * (show ℂ →L[ℂ] ℂ from (μ ⟨b, w⟩).2) 1
            rw [hμ.2.1 b a w]; rfl
          have hQ1_surj : ∀ b : Y, Function.Surjective (fun w : E b => Q₁ ⟨b, w⟩) := by
            intro b c
            obtain ⟨z, hz⟩ := hμ.2.2.1 ⟨b, c • ContinuousLinearMap.id ℂ ℂ⟩
            have hzb : z.1 = b := (hμ.1 z).symm.trans (congrArg Bundle.TotalSpace.proj hz)
            cases z with
            | mk b' v' =>
              dsimp only at hzb; subst hzb
              refine ⟨v', ?_⟩
              have hf := congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hz
              change (show ℂ →L[ℂ] ℂ from (μ ⟨b', v'⟩).2) 1 = c
              rw [hf]; simp
          have hQ1_eq : Q₁ ⟨b₁, w₁⟩ = Q₁ ⟨b₁, w₀⟩ := by simp [Q₁, hμ_fib]
          have hneg : w₁ = -w₀ :=
            (quadraticLine_same_square E Q₁ hQ1_hom hQ1_surj b₁ w₁ w₀ hQ1_eq).resolve_left hne_w
          change complexLineScale E (β 1, g₀ 1) = complexLineScale E (β 0, g₀ 0)
          rw [h1, h0, hβ1, hβ0, hneg]
          simp [complexLineScale]
    let a : ℝ → ℂ := fun t => Complex.exp (-((2 * Real.pi * t : ℝ) : ℂ) * I)
    have ha : ContDiff ℝ ∞ a := by
      have hR : ContDiff ℝ ∞ (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
      exact (hR.neg.mul contDiff_const).cexp
    have hp : Function.Periodic a 1 := by
      intro t
      change Complex.exp _ = Complex.exp _
      rw [show -((2 * Real.pi * (t+1) : ℝ) : ℂ) * I =
        -((2 * Real.pi * t : ℝ) : ℂ) * I - 2*Real.pi*I by push_cast; ring,
        sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    refine ⟨a, g, ha, hp, fun t => Complex.exp_ne_zero _, hg₀_base, hg_closed, ?_⟩
    intro s
    change (show ℂ →L[ℂ] ℂ from (μ ⟨(g₀ s).1, β s • (g₀ s).2⟩).2) (α s * surfaceCurveVelocity u s.1) = 1
    rw [hμ.2.1 (g₀ s).1 (β s) (g₀ s).2]
    have hlin := map_smul (show ℂ →L[ℂ] ℂ from (μ (g₀ s)).2) (α s) (surfaceCurveVelocity u s.1)
    change β s ^ 2 * (show ℂ →L[ℂ] ℂ from (μ (g₀ s)).2) (α s * surfaceCurveVelocity u s.1) = 1
    rw [show α s * surfaceCurveVelocity u s.1 = α s • surfaceCurveVelocity u s.1 from rfl, hlin]
    simp only [smul_eq_mul]
    rw [hg₀_one s, mul_one, hβsq_α s]

private theorem smoothSpin_rebase {B F : Type*} {D : B → Type*}
    (p : Bundle.TotalSpace F D) {y : B} (h : p.1 = y) :
    (⟨y, h ▸ p.2⟩ : Bundle.TotalSpace F D) = p := by cases h; rfl

/-- Definition 8.1(4): on the genuine parameter circle both witnesses are everywhere smooth
(in the full periodic real parameter, including the seam) and their spin pairing is exactly one.
The domain surface has arbitrary genus; embeddedness is unnecessary for this lifting assertion. -/
theorem paper_definition_8_1_part_4_smooth_closed_lift
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    (hμ : IsSurfaceSpinSquare E μ) (u : C(OrientationCircle,Y))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t, surfaceCurveVelocity u t ≠ 0) :
    ∃ (V : C(OrientationCircle, TangentBundle 𝓘(ℂ) Y))
      (G : C(OrientationCircle, Bundle.TotalSpace ℂ E)),
      ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (fun t : ℝ => V (t : OrientationCircle)) ∧
      ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
        (fun t : ℝ => G (t : OrientationCircle)) ∧
      ∀ z, (V z).1 = u z ∧ (G z).1 = u z ∧ (show ℂ from (V z).2) ≠ 0 ∧
        (show ℂ →L[ℂ] ℂ from (μ (G z)).2) (show ℂ from (V z).2) = 1 := by
  obtain ⟨a,g,ha,hper,han,hbase,hend,hnorm⟩ :=
    smoothSpin_normalized_interval_twist E μ hμ u (hu.of_le (by simp)) regular
  let F := fun t : ℝ => (⟨u (t : OrientationCircle),a t * surfaceCurveVelocity u t⟩ :
    TangentBundle 𝓘(ℂ) Y)
  have hFs : ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ F :=
    surfaceSpin_velocity_times_smooth_scalar u hu a ha
  have hFp : Function.Periodic F 1 := by
    intro t
    refine Bundle.TotalSpace.ext (congrArg u (AddCircle.coe_add_period (1:ℝ) t)) (heq_of_eq ?_)
    change a (t+1) * surfaceCurveVelocity u (t+1) = a t * surfaceCurveVelocity u t
    rw [hper t,surfaceCurveVelocity_periodic]
  have hF01 : F 0 = F 1 := by simpa using (hFp 0).symm
  let V : C(OrientationCircle, TangentBundle 𝓘(ℂ) Y) :=
    ⟨AddCircle.liftIco 1 0 F, AddCircle.liftIco_zero_continuous hF01 hFs.continuous.continuousOn⟩
  have hVF (t : ℝ) : V (t : OrientationCircle) = F t := by
    let x := AddCircle.equivIco (1:ℝ) 0 (t : OrientationCircle)
    change F x.1 = F t
    exact smoothSpin_periodic_eq hFp AddCircle.coe_equivIco
  obtain ⟨G,hG⟩ := smoothSpin_interval_descend g hend
  have hb (z : OrientationCircle) : (G z).1 = u z := by
    obtain ⟨s,rfl⟩ := smoothSpin_circle_rep z
    rw [hG, hbase]
  have hp (z : OrientationCircle) :
      (V z).1 = u z ∧ (show ℂ from (V z).2) ≠ 0 ∧
      (show ℂ →L[ℂ] ℂ from (μ (G z)).2) (show ℂ from (V z).2) = 1 := by
    obtain ⟨s,rfl⟩ := smoothSpin_circle_rep z
    rw [hVF, hG]
    exact ⟨rfl, mul_ne_zero (han _) (regular _), hnorm s⟩
  let S : ∀ z, E (u z) := fun z => (hb z) ▸ (G z).2
  have seq (z) : (⟨u z,S z⟩ : Bundle.TotalSpace ℂ E) = G z := smoothSpin_rebase (G z) (hb z)
  refine ⟨V,G,?_,?_,fun z => ⟨(hp z).1,hb z,(hp z).2⟩⟩
  · simpa only [hVF] using hFs
  · have gs : ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (fun t : ℝ =>
        (⟨u (t : OrientationCircle),S (t : OrientationCircle)⟩ : Bundle.TotalSpace ℂ E)) := by
      intro x
      apply surface_normalized_spin_lift_smoothAt E μ hμ
        (γ:=fun t : ℝ => u (t : OrientationCircle))
        (v:=fun t : ℝ => a t * surfaceCurveVelocity u t) (hFs x)
      · simp only [seq]
        exact G.continuous.continuousAt.comp (AddCircle.continuous_mk' (1:ℝ)).continuousAt
      · filter_upwards with t
        change (show ℂ →L[ℂ] ℂ from (μ ⟨u (t : OrientationCircle), S (t : OrientationCircle)⟩).2)
          (a t * surfaceCurveVelocity u t) = 1
        rw [seq]
        have h := (hp (t : OrientationCircle)).2.2
        rw [hVF] at h
        exact h
    simpa only [seq] using gs

/-- Restrict a field on the actual circle to the unit interval used to define its winding. -/
def surfaceSpinCircleInterval {X : Type*} [TopologicalSpace X] (F : C(OrientationCircle,X)) :
    C(unitInterval,X) :=
  ⟨fun s => F (s.1 : OrientationCircle), F.continuous.comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)⟩

/-- The literal smooth lifting criterion for a fixed smooth field along a smooth closed curve.
The function is defined on the quotient circle and is smooth on the full real parameter line. -/
def HasSurfaceSmoothClosedSpinLift {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (u : C(OrientationCircle,Y)) (V : C(OrientationCircle,TangentBundle 𝓘(ℂ) Y)) : Prop :=
  ∃ G : OrientationCircle → Bundle.TotalSpace ℂ E,
    ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (fun t : ℝ => G (t : OrientationCircle)) ∧
    ∀ z, (G z).1 = u z ∧ ∃ r : ℝ, 0 < r ∧
      (show ℂ →L[ℂ] ℂ from (μ (G z)).2) (show ℂ from (V z).2) = (r:ℂ)

/-- For a smooth field the winding code's continuous lifting predicate and the manuscript's
smooth lifting predicate are equivalent. The choice of lift is allowed to change. -/
theorem paper_definition_8_1_part_4_smooth_lift_iff
    (hμ : IsSurfaceSpinSquare E μ) (u : C(OrientationCircle,Y))
    (V : C(OrientationCircle,TangentBundle 𝓘(ℂ) Y)) (hVb : ∀ z, (V z).1 = u z)
    (hVs : ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun t : ℝ => V (t : OrientationCircle))) :
    HasSurfaceSmoothClosedSpinLift μ u V ↔
      HasSurfaceClosedSpinLift E μ u (surfaceSpinCircleInterval V) := by
  constructor
  · rintro ⟨G,hG,hp⟩
    let g : C(unitInterval,Bundle.TotalSpace ℂ E) :=
      ⟨fun s => G (s.1 : OrientationCircle), hG.continuous.comp continuous_subtype_val⟩
    refine ⟨g,fun s => (hp _).1,?_,fun s => (hp _).2⟩
    change G ((1 : ℝ) : OrientationCircle) = G ((0 : ℝ) : OrientationCircle)
    rw [AddCircle.coe_period,AddCircle.coe_zero]
  · rintro ⟨g,hgb,hge,hpos⟩
    obtain ⟨G,hG⟩ := smoothSpin_interval_descend g hge
    have hb (z : OrientationCircle) : (G z).1 = u z := by
      obtain ⟨s,rfl⟩ := smoothSpin_circle_rep z
      rw [hG,hgb]
    let S : ∀ z, E (u z) := fun z => (hb z) ▸ (G z).2
    let W : ∀ z, TangentSpace 𝓘(ℂ) (u z) := fun z => (V z).2
    have heS (z) : (⟨u z,S z⟩ : Bundle.TotalSpace ℂ E) = G z := smoothSpin_rebase (G z) (hb z)
    have heW (z) : (⟨u z,W z⟩ : TangentBundle 𝓘(ℂ) Y) = V z :=
      Bundle.TotalSpace.ext (hVb z).symm (heq_of_eq rfl)
    have hv : ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (fun t : ℝ =>
        (⟨u (t : OrientationCircle), W (t : OrientationCircle)⟩ : TangentBundle 𝓘(ℂ) Y)) := by
      simpa only [heW] using hVs
    have hs : Continuous (fun t : ℝ =>
        (⟨u (t : OrientationCircle),S (t : OrientationCircle)⟩ : Bundle.TotalSpace ℂ E)) := by
      simp only [heS]
      exact G.continuous.comp (AddCircle.continuous_mk' (1:ℝ))
    have hp (z : OrientationCircle) : ∃ r : ℝ, 0 < r ∧
        (show ℂ →L[ℂ] ℂ from (μ ⟨u z,S z⟩).2) (show ℂ from W z) = (r:ℂ) := by
      rw [heS]
      obtain ⟨s,rfl⟩ := smoothSpin_circle_rep z
      rw [hG]
      exact hpos s
    let R := surfaceSpinNormalizedPositiveSection E μ u W S
    have hr := surfaceSpinNormalizedPositiveSection_smooth E μ hμ (IM:=𝓘(ℝ))
      (γ:=fun t : ℝ => u (t : OrientationCircle))
      (v:=fun t : ℝ => W (t : OrientationCircle)) (s:=fun t : ℝ => S (t : OrientationCircle))
      hv hs (fun t => hp _)
    refine ⟨fun z => ⟨u z,R z⟩,hr.1,fun z => ⟨rfl,1,zero_lt_one,?_⟩⟩
    obtain ⟨s,rfl⟩ := smoothSpin_circle_rep z
    exact (hr.2 s.1).trans (by simp)


/-- The winding value already used by the homology developments is exactly the paper's value
for every manuscript-smooth lifting field, along any smooth regular closed curve. -/
theorem paper_definition_8_1_part_4_smooth_winding
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    (hμ : IsSurfaceSpinSquare E μ) (u : C(OrientationCircle,Y))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t, surfaceCurveVelocity u t ≠ 0)
    (V : C(OrientationCircle,TangentBundle 𝓘(ℂ) Y)) (hVb : ∀ z, (V z).1 = u z)
    (hVn : ∀ z, (show ℂ from (V z).2) ≠ 0)
    (hVs : ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun t : ℝ => V (t : OrientationCircle)))
    (hlift : HasSurfaceSmoothClosedSpinLift μ u V) :
    let v := surfaceSpinCircleInterval V
    let hb : ∀ s : unitInterval, (v s).1 = u (s.1 : OrientationCircle) := fun s => hVb _
    let hn : ∀ s : unitInterval, (show ℂ from (v s).2) ≠ 0 := fun s => hVn _
    let hc : v 1 = v 0 := by
      change V ((1 : ℝ) : OrientationCircle) = V ((0 : ℝ) : OrientationCircle)
      rw [AddCircle.coe_period,AddCircle.coe_zero]
    let h1 := hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    surfaceCurveSpinValue E μ hμ u h1 regular =
      (circleLoopWinding (surfaceCurveTangentRatio u h1 regular v hb hn)
        (surfaceCurveTangentRatio_closed u h1 regular v hb hc hn) : ZMod 2) + 1 := by
  intro v hb hn hc h1
  exact (paper_definition_8_1_part_4_general_surface_curve E μ hμ u h1 regular).2
    v hb hc hn ((paper_definition_8_1_part_4_smooth_lift_iff E μ hμ u V hVb hVs).1 hlift)

end TwoAxisHelicoid.Paper
