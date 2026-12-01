import TwoAxisHelicoid.MarkedDiskGreenExistence
import TwoAxisHelicoid.DiskGreenModulus
import TwoAxisHelicoid.UnivalentSurfaceCoordinate
import TwoAxisHelicoid.PuncturedTorusRealOrientation
import TwoAxisHelicoid.GeometricHelicoidHypotheses
import TwoAxisHelicoid.TubePushOffDistance
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.Cutoff.Basic

/-!
Green-function parametrization of sub-disks for the push-off interface.

Let `M` carry a holomorphic atlas in which the position `Y` is a regular
immersion (the isothermal atlas of a minimal surface), and let `V ⊆ M` be an
open set homeomorphic to the plane, for instance a component of `B ∩ Σ`
cut out by a transverse sphere (`distant_transverse_ball_components_are_disks`).
For a compact `K ⊆ V`, the steps are:
* a marked ball `T⁻¹(ball 0 R) ⊆ V` containing `K` carries a Green modulus
  (`marked_disk_dirichlet_green`);
* that gives a biholomorphism `F` onto the unit disk
  (`disk_coordinate_from_green_modulus`);
* `z ↦ Y(F⁻¹(σ z))`, with `σ < 1` chosen so that `F(K)` lies inside
  `ball 0 σ`, is a smooth immersion on a disk of radius `1/σ > 1`;
* after a cutoff, it and its cross-product unit normal satisfy exactly the
  hypotheses `surface`, `injective` and `immersed` of `tube_pushoff_competitor`,
  and the closed disk covers `K`.
No boundary regularity of `F` is needed (as in `tube_riemann_disk_exhaustion`).

For an original smooth helicoid the holomorphic atlas is the oriented
isothermal atlas of `punctured_torus_minimal_induced_oriented_atlas`.

Reuses `marked_disk_dirichlet_green` (MarkedDiskGreenExistence),
`markedBallPlaneHomeomorph` (MarkedDiskCompactBoundary),
`disk_coordinate_from_green_modulus` (DiskGreenModulus),
`univalent_surface_chart_regular` (UnivalentSurfaceCoordinate),
`punctured_torus_minimal_induced_oriented_atlas` (PuncturedTorusRealOrientation),
`chartEuclideanTangent_iff_unitNormal`, `euclideanUnitChartNormal_unit`
(EuclideanUnitChartNormal), the TubeChartShape lemmas, `TubeUnitNormalAt`
(TubePushOffDistance), the 1-D analytic inverse function theorem of Mathlib,
and the vendored cutoff lemmas.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric Complex
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Charts of an open subset are restrictions of the ambient charts. -/
theorem tube_opens_chart_symm {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (U : TopologicalSpace.Opens M) (x : U) {y : ℂ} (hy : y∈(chartAt ℂ x).target) :
    ((chartAt ℂ x).symm y : M)=(chartAt ℂ (x:M)).symm y ∧ y∈(chartAt ℂ (x:M)).target :=
  ⟨(chartAt ℂ (x:M)).subtypeRestr_symm_apply ⟨x⟩ hy,
    (chartAt ℂ (x:M)).subtypeRestr_target_subset ⟨x⟩ hy⟩

/-- On an open subset of an open subset, the chart expression of a map
agrees near each chart point with the ambient chart expression. -/
theorem tube_opens2_chart_eventually {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {V : TopologicalSpace.Opens M} {D : TopologicalSpace.Opens V} (Y : M → Fin 3 → ℝ) (x : D)
    {u : ℂ} (hu : u∈(chartAt ℂ x).target) :
    ((Y ∘ fun x : D => ((x : V) : M)) ∘ (chartAt ℂ x).symm)=ᶠ[𝓝 u]
        (Y ∘ (chartAt ℂ ((x : V) : M)).symm) ∧ u∈(chartAt ℂ ((x : V) : M)).target := by
  refine ⟨?_,(tube_opens_chart_symm V (x:V) (tube_opens_chart_symm D x hu).2).2⟩
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds hu] with u' hu'
  obtain ⟨a1,b1⟩ := tube_opens_chart_symm D x hu'
  obtain ⟨a2,_⟩ := tube_opens_chart_symm V (x:V) b1
  show Y (((chartAt ℂ x).symm u' : V) : M)=Y ((chartAt ℂ ((x : V) : M)).symm u')
  rw [a1,a2]

/-- The unit normal of a smooth immersed parametrization is smooth. -/
theorem tube_unit_normal_contDiffAt {ψ : ℂ → Fin 3 → ℝ} {z : ℂ} (smooth : ContDiffAt ℝ ∞ ψ z)
    (inj : Injective (fderiv ℝ ψ z)) : ContDiffAt ℝ ∞ (euclideanUnitChartNormal ψ) z := by
  have hc := coordinateToEuclidean.contDiff.contDiffAt.comp z (tube_tangent_cross_contDiffAt smooth)
  have ne : coordinateToEuclidean (surfaceTangentCross ψ z)≠0 := fun h =>
    surfaceTangentCross_ne_zero_of_injective inj <|
      surfaceCartesianEquiv.symm.injective (h.trans coordinateToEuclidean.map_zero.symm)
  exact ((hc.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul hc

/-- The unit normal of an immersed parametrization is orthogonal to its
tangent vectors. -/
theorem tube_unit_normal_tangent {ψ : ℂ → Fin 3 → ℝ} {z : ℂ} (inj : Injective (fderiv ℝ ψ z))
    (u : ℂ) : ⟪euclideanUnitChartNormal ψ z,coordinateToEuclidean (fderiv ℝ ψ z u)⟫=0 := by
  have h := (chartEuclideanTangent_iff_unitNormal (M := ℂ) (F := ψ)
    (e := OpenPartialHomeomorph.refl ℂ) inj (coordinateToEuclidean (fderiv ℝ ψ z u))).mp ⟨u,rfl⟩
  rw [real_inner_comm]
  exact h

/-- The inverse of a univalent holomorphic function on a Riemann surface is,
near each value, a chart inverse composed with a holomorphic function of
nonzero derivative. -/
theorem tube_univalent_local_inverse {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ,ℂ) ω D] [Nonempty D] {F : D → ℂ} (hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F)
    (inj : Injective F) (x : D) :
    ∃ g : ℂ → ℂ,AnalyticAt ℂ g (F x) ∧ g (F x)=chartAt ℂ x x ∧ deriv g (F x)≠0 ∧
      ∀ᶠ y in 𝓝 (F x),g y∈(chartAt ℂ x).target ∧ invFun F y=(chartAt ℂ x).symm (g y) := by
  have hxc : x∈(chartAt ℂ x).source := mem_chart_source ℂ x
  have hat : chartAt ℂ x x∈(chartAt ℂ x).target := (chartAt ℂ x).map_source hxc
  obtain ⟨an,reg⟩ := univalent_surface_chart_regular hol inj x (chartAt ℂ x x) hat
  have fval : (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)=F x := by
    show F ((chartAt ℂ x).symm (chartAt ℂ x x))=F x
    rw [(chartAt ℂ x).left_inv hxc]
  have hs := an.hasStrictDerivAt
  have ag := an.analyticAt_localInverse reg
  have left := hs.eventually_left_inverse reg
  have right := hs.eventually_right_inverse reg
  have dg := (hs.to_localInverse reg).hasDerivAt
  have g0 := left.self_of_nhds
  refine ⟨hs.localInverse _ _ _ reg,by rw [← fval]; exact ag,by rw [← fval]; exact g0,?_,?_⟩
  · rw [← fval,dg.deriv]
    exact inv_ne_zero reg
  · rw [← fval]
    have pre := dg.continuousAt.preimage_mem_nhds
      (show (chartAt ℂ x).target∈𝓝 (hs.localInverse _ _ _ reg
        ((F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))) by
        rw [g0]
        exact (chartAt ℂ x).open_target.mem_nhds hat)
    filter_upwards [right,pre] with y hy ht
    refine ⟨ht,?_⟩
    have h1 : F ((chartAt ℂ x).symm (hs.localInverse _ _ _ reg y))=y := hy
    have h2 : F (invFun F y)=y := invFun_eq ⟨_,h1⟩
    exact inj (h2.trans h1.symm)

/-- **Green-function sub-disk data.** In a holomorphic atlas where the
position is a regular immersion, every compact subset of an open set
homeomorphic to the plane is covered by a smooth disk satisfying the
`surface`, `injective` and `immersed` hypotheses of the push-off interface. -/
theorem tube_green_disk_data {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] {Y : M → Fin 3 → ℝ} (embedded : Injective Y)
    (isothermal : ∀ x : M,RegularImmersionChart Y (chartAt ℂ x))
    {V : TopologicalSpace.Opens M} (T : V ≃ₜ ℂ) {K : Set M} (hK : IsCompact K) (hKV : K⊆V) :
    ∃ φ n : ℂ → 𝔼,ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧
      (∀ z∈closedBall (0:ℂ) 1,∃ m∈(V : Set M),φ z=coordinateToEuclidean (Y m) ∧
        TubeUnitNormalAt Y m (n z)) ∧
      InjOn φ (sphere (0:ℂ) 1) ∧ (∀ w∈sphere (0:ℂ) 1,fderiv ℝ φ w (w*I)≠0) ∧
      ∀ k∈K,∃ z∈ball (0:ℂ) 1,φ z=coordinateToEuclidean (Y k) := by
  classical
  -- a marked ball of `V` containing `K`
  have KVc : IsCompact ((Subtype.val : V → M) ⁻¹' K) :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKV)).mpr hK
  obtain ⟨R₀,hR₀⟩ := (KVc.image T.continuous).isBounded.subset_ball (0:ℂ)
  obtain ⟨R,hR⟩ : ∃ R : ℝ,R=max R₀ 1 := ⟨_,rfl⟩
  have Rpos : 0<R := by rw [hR]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have KD : ∀ k∈K,∃ x : markedBallDomain T R,((x : V) : M)=k := by
    intro k hk
    have kV : k∈(V : Set M) := hKV hk
    refine ⟨⟨⟨k,kV⟩,?_⟩,rfl⟩
    show T ⟨k,kV⟩∈ball (0:ℂ) R
    exact ball_subset_ball (by rw [hR]; exact le_max_left _ _) (hR₀ ⟨⟨k,kV⟩,hk,rfl⟩)
  -- the Green coordinate of the marked ball
  obtain ⟨p,ρ,hρ⟩ := marked_disk_dirichlet_green T Rpos
  obtain ⟨F,Fhol,Finj,Frange,_⟩ :=
    disk_coordinate_from_green_modulus (markedBallPlaneHomeomorph T Rpos) hρ
  have : Nonempty (markedBallDomain T R) := ⟨p⟩
  let ι : markedBallDomain T R → M := fun x => ((x : V) : M)
  have ιinj : Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have FG : ∀ w∈ball (0:ℂ) 1,F (invFun F w)=w := fun w hw =>
    invFun_eq (by rw [← Frange] at hw; exact hw)
  -- the image of `K` lies in a smaller disk
  have KDc : IsCompact (ι ⁻¹' K) :=
    ((IsInducing.subtypeVal.comp IsInducing.subtypeVal).isCompact_preimage_iff
      (fun k hk => by obtain ⟨x,hx⟩ := KD k hk; exact ⟨x,hx⟩)).mpr hK
  have FKsub : F '' (ι ⁻¹' K)⊆ball (0:ℂ) 1 := by
    rintro _ ⟨x,_,rfl⟩
    rw [← Frange]
    exact ⟨x,rfl⟩
  obtain ⟨s,hs1,hsK⟩ := exists_lt_subset_ball (KDc.image Fhol.continuous).isClosed FKsub
  have m1 : max s 0<1 := max_lt hs1 one_pos
  have m0 : 0≤max s 0 := le_max_right _ _
  obtain ⟨σ,hσ⟩ : ∃ σ : ℝ,σ=(1+max s 0)/2 := ⟨_,rfl⟩
  have σpos : 0<σ := by rw [hσ]; linarith
  have σlt : σ<1 := by rw [hσ]; linarith
  have sσ : max s 0<σ := by rw [hσ]; linarith
  have σne : (σ:ℂ)≠0 := ofReal_ne_zero.mpr σpos.ne'
  have normσ : ‖(σ:ℂ)‖=σ := by rw [norm_real,Real.norm_of_nonneg σpos.le]
  have ρ₁gt : 1<1/σ := one_lt_one_div σpos σlt
  have memW : ∀ z∈ball (0:ℂ) (1/σ),(σ:ℂ)*z∈ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,normσ]
    rw [mem_ball_zero_iff,lt_div_iff₀ σpos] at hz
    linarith
  -- the parametrization and its local structure
  let ψ : ℂ → Fin 3 → ℝ := fun z => Y (ι (invFun F ((σ:ℂ)*z)))
  have localψ : ∀ z∈ball (0:ℂ) (1/σ),ContDiffAt ℝ ∞ ψ z ∧ Injective (fderiv ℝ ψ z) ∧
      ∀ v : ℂ,∃ u : ℂ,fderiv ℝ (Y ∘ (chartAt ℂ (ι (invFun F ((σ:ℂ)*z)))).symm)
        (chartAt ℂ (ι (invFun F ((σ:ℂ)*z))) (ι (invFun F ((σ:ℂ)*z)))) v=fderiv ℝ ψ z u := by
    intro z hz
    obtain ⟨w,hw⟩ : ∃ w,w=(σ:ℂ)*z := ⟨_,rfl⟩
    have wball : w∈ball (0:ℂ) 1 := hw ▸ memW z hz
    obtain ⟨x,hx⟩ : ∃ x,x=invFun F w := ⟨_,rfl⟩
    have Fx : F x=w := by rw [hx]; exact FG w wball
    rw [← hw,← hx]
    obtain ⟨g,ag,g0,dg0,near⟩ := tube_univalent_local_inverse Fhol Finj x
    rw [Fx] at ag g0 dg0 near
    have hat : chartAt ℂ x x∈(chartAt ℂ x).target :=
      (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    obtain ⟨eqΨ,_⟩ := tube_opens2_chart_eventually Y x hat
    obtain ⟨hΨs,hΨi⟩ := (show RegularImmersionChart (Y ∘ ι) (chartAt ℂ x) from fun u hu => by
      obtain ⟨eq,t⟩ := tube_opens2_chart_eventually Y x hu
      obtain ⟨sm,inj⟩ := isothermal ((x : V) : M) u t
      exact ⟨sm.congr_of_eventuallyEq eq,by rw [eq.fderiv_eq]; exact inj⟩) (chartAt ℂ x x) hat
    -- the holomorphic factor
    let k : ℂ → ℂ := fun z' => g ((σ:ℂ)*z')
    have hk : HasDerivAt k (deriv g w*((σ:ℂ)*1)) z := by
      have hg : HasDerivAt g (deriv g w) ((fun z' : ℂ => (σ:ℂ)*z') z) := by
        show HasDerivAt g (deriv g w) ((σ:ℂ)*z)
        rw [← hw]
        exact ag.differentiableAt.hasDerivAt
      exact hg.comp z ((hasDerivAt_id z).const_mul (σ:ℂ))
    have k' : deriv g w*((σ:ℂ)*1)≠0 := mul_ne_zero dg0 (by rw [mul_one]; exact σne)
    have kz : k z=chartAt ℂ x x := by
      show g ((σ:ℂ)*z)=chartAt ℂ x x
      rw [← hw]
      exact g0
    have kC : ContDiffAt ℝ ∞ k z := by
      have hg : ContDiffAt ℂ ∞ g ((fun z' : ℂ => (σ:ℂ)*z') z) := by
        show ContDiffAt ℂ ∞ g ((σ:ℂ)*z)
        rw [← hw]
        exact ag.contDiffAt
      exact (hg.comp z (contDiffAt_const.mul contDiffAt_id)).restrict_scalars ℝ
    -- `ψ` is the chart expression composed with `k` near `z`
    have eqψ : ψ=ᶠ[𝓝 z] ((Y ∘ ι) ∘ (chartAt ℂ x).symm) ∘ k := by
      have tend : Tendsto (fun z' : ℂ => (σ:ℂ)*z') (𝓝 z) (𝓝 w) := by
        rw [hw]
        exact (continuous_const.mul continuous_id).tendsto z
      filter_upwards [tend.eventually near] with z' hz'
      show Y (ι (invFun F ((σ:ℂ)*z')))=Y (ι ((chartAt ℂ x).symm (g ((σ:ℂ)*z'))))
      rw [hz'.2]
    have smoothΨ : ContDiffAt ℝ ∞ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (k z) := by
      rw [kz]
      exact hΨs
    have hfd : HasFDerivAt (((Y ∘ ι) ∘ (chartAt ℂ x).symm) ∘ k)
        ((fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w*((σ:ℂ)*1))).restrictScalars ℝ))
        z := by
      have hΨd : HasFDerivAt ((Y ∘ ι) ∘ (chartAt ℂ x).symm)
          (fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) (k z) := by
        rw [kz]
        exact (hΨs.differentiableAt (by simp)).hasFDerivAt
      exact hΨd.comp z (hk.hasFDerivAt.restrictScalars ℝ)
    have fdψ : fderiv ℝ ψ z=(fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w*((σ:ℂ)*1))).restrictScalars ℝ) := by
      rw [eqψ.fderiv_eq]
      exact hfd.fderiv
    have apply : ∀ u : ℂ,fderiv ℝ ψ z u=
        fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) (u*(deriv g w*((σ:ℂ)*1))) := by
      intro u
      rw [fdψ]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply,one_apply_eq_self,smul_eq_mul]
    refine ⟨(smoothΨ.comp z kC).congr_of_eventuallyEq eqψ,?_,?_⟩
    · intro a b hab
      rw [apply,apply] at hab
      have := hΨi hab
      exact mul_right_cancel₀ k' this
    · intro v
      refine ⟨v/(deriv g w*((σ:ℂ)*1)),?_⟩
      rw [apply,div_mul_cancel₀ v k']
      have e := congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L v) (eqΨ.fderiv_eq (𝕜 := ℝ))
      exact e.symm
  -- cutoff to a globally smooth disk
  have φ₀smooth : ContDiffOn ℝ ∞ (fun z => coordinateToEuclidean (ψ z)) (ball (0:ℂ) (1/σ)) :=
    fun z hz => (coordinateToEuclidean.contDiff.contDiffAt.comp z (localψ z hz).1).contDiffWithinAt
  have n₀smooth : ContDiffOn ℝ ∞ (euclideanUnitChartNormal ψ) (ball (0:ℂ) (1/σ)) :=
    fun z hz => (tube_unit_normal_contDiffAt (localψ z hz).1 (localψ z hz).2.1).contDiffWithinAt
  obtain ⟨χ,χs,χone,χsupp,_⟩ := DifferentialGeometry.Analysis.exists_bump_one_on
    (isCompact_closedBall (0:ℂ) ((1+1/σ)/2)) isOpen_ball
    (closedBall_subset_ball (show (1+1/σ)/2<1/σ by linarith))
  have φs := DifferentialGeometry.Analysis.contDiff_cutoff_smul isOpen_ball χs χsupp φ₀smooth
  have ns := DifferentialGeometry.Analysis.contDiff_cutoff_smul isOpen_ball χs χsupp n₀smooth
  have agree : ∀ z∈closedBall (0:ℂ) ((1+1/σ)/2),∀ G : ℂ → 𝔼,χ z•G z=G z := fun z hz G => by
    rw [χone hz,Pi.one_apply,one_smul]
  have inner : ∀ z∈closedBall (0:ℂ) 1,z∈closedBall (0:ℂ) ((1+1/σ)/2) ∧ z∈ball (0:ℂ) (1/σ) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨by rw [mem_closedBall_zero_iff]; linarith,by rw [mem_ball_zero_iff]; linarith⟩
  refine ⟨fun z => χ z•coordinateToEuclidean (ψ z),fun z => χ z•euclideanUnitChartNormal ψ z,
    φs,ns,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨h1,h2⟩ := inner z hz
    obtain ⟨_,hinj,tang⟩ := localψ z h2
    let m := ι (invFun F ((σ:ℂ)*z))
    refine ⟨m,(invFun F ((σ:ℂ)*z)).1.2,?_,?_⟩
    · show χ z•coordinateToEuclidean (ψ z)=_
      rw [agree z h1 (fun z => coordinateToEuclidean (ψ z))]
    · show TubeUnitNormalAt Y m (χ z•euclideanUnitChartNormal ψ z)
      rw [agree z h1 (euclideanUnitChartNormal ψ)]
      refine ⟨euclideanUnitChartNormal_unit hinj,chartAt ℂ m,isothermal m,mem_chart_source ℂ m,?_⟩
      intro v
      rw [tube_chart_position_fderiv (isothermal m) (mem_chart_target ℂ m)]
      obtain ⟨u,hu⟩ := tang v
      show ⟪euclideanUnitChartNormal ψ z,coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ m).symm)
        (chartAt ℂ m m) v)⟫=0
      rw [hu]
      exact tube_unit_normal_tangent hinj u
  · intro z hz w hw h
    have hz' := inner z (sphere_subset_closedBall hz)
    have hw' := inner w (sphere_subset_closedBall hw)
    have h' : χ z•coordinateToEuclidean (ψ z)=χ w•coordinateToEuclidean (ψ w) := h
    rw [agree z hz'.1 (fun z => coordinateToEuclidean (ψ z)),
      agree w hw'.1 (fun z => coordinateToEuclidean (ψ z))] at h'
    have hY := embedded (tube_coordinate_injective h')
    have hG := ιinj hY
    have hσ' : (σ:ℂ)*z=(σ:ℂ)*w := by
      rw [← FG _ (memW z hz'.2),← FG _ (memW w hw'.2)]
      exact congrArg F hG
    exact mul_left_cancel₀ σne hσ'
  · intro w hw
    have hw' := inner w (sphere_subset_closedBall hw)
    obtain ⟨hsm,hinj,_⟩ := localψ w hw'.2
    have near : (fun z => χ z•coordinateToEuclidean (ψ z))=ᶠ[𝓝 w]
        fun z => coordinateToEuclidean (ψ z) := by
      have hw1 : ‖w‖=1 := mem_sphere_zero_iff_norm.mp hw
      filter_upwards [isOpen_ball.mem_nhds (show w∈ball (0:ℂ) ((1+1/σ)/2) by
        rw [mem_ball_zero_iff]; linarith)] with z hz
      exact agree z (ball_subset_closedBall hz) (fun z => coordinateToEuclidean (ψ z))
    have hfd : HasFDerivAt (fun z => coordinateToEuclidean (ψ z))
        (coordinateToEuclidean.comp (fderiv ℝ ψ w)) w :=
      coordinateToEuclidean.hasFDerivAt.comp w (hsm.differentiableAt (by simp)).hasFDerivAt
    rw [near.fderiv_eq,hfd.fderiv]
    intro h0
    have w0 : w*I≠0 := mul_ne_zero (by rintro rfl; simp at hw) I_ne_zero
    exact w0 (hinj (tube_coordinate_injective (h0.trans (map_zero _).symm) |>.trans
      (map_zero _).symm))
  · intro k hk
    obtain ⟨x,hx⟩ := KD k hk
    have Fx : F x∈ball (0:ℂ) s := hsK ⟨x,show ι x∈K by rw [show ι x=k from hx]; exact hk,rfl⟩
    refine ⟨F x/(σ:ℂ),?_,?_⟩
    · rw [mem_ball_zero_iff,norm_div,normσ,div_lt_one σpos]
      have := mem_ball_zero_iff.mp Fx
      linarith [le_max_left s 0]
    · have hin : F x/(σ:ℂ)∈closedBall (0:ℂ) 1 := by
        rw [mem_closedBall_zero_iff,norm_div,normσ,div_le_one σpos]
        have := mem_ball_zero_iff.mp Fx
        linarith [le_max_left s 0]
      show χ (F x/(σ:ℂ))•coordinateToEuclidean (ψ (F x/(σ:ℂ)))=_
      rw [agree _ (inner _ hin).1 (fun z => coordinateToEuclidean (ψ z))]
      show coordinateToEuclidean (Y (ι (invFun F ((σ:ℂ)*(F x/(σ:ℂ))))))=_
      rw [mul_div_cancel₀ _ σne,leftInverse_invFun Finj x,← hx]

/-- The Green sub-disk data for an original smooth helicoid: every compact
subset of an open subset homeomorphic to the plane is covered by a smooth
disk with the push-off hypotheses. -/
theorem original_green_disk_data (s : OriginalSmoothHelicoid)
    {V : TopologicalSpace.Opens s.carrier} (T : V ≃ₜ ℂ) {K : Set s.carrier} (hK : IsCompact K)
    (hKV : K⊆V) :
    ∃ φ n : ℂ → 𝔼,ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧
      (∀ z∈closedBall (0:ℂ) 1,∃ m∈(V : Set s.carrier),φ z=coordinateToEuclidean (s.position m) ∧
        TubeUnitNormalAt s.position m (n z)) ∧
      InjOn φ (sphere (0:ℂ) 1) ∧ (∀ w∈sphere (0:ℂ) 1,fderiv ℝ φ w (w*I)≠0) ∧
      ∀ k∈K,∃ z∈ball (0:ℂ) 1,φ z=coordinateToEuclidean (s.position k) := by
  obtain ⟨_,_,S,hS,charts⟩ := punctured_torus_minimal_induced_oriented_atlas s.topologicalType
    s.smooth s.immersion s.minimal
  let _ := S
  let _ := hS
  exact tube_green_disk_data s.closedEmbedding.injective
    (fun x => (charts _ (chart_mem_atlas ℂ x)).1.1) T hK hKV

/-- The interior of a topological closed disk is homeomorphic to the plane. -/
theorem tube_disk_homeomorph_plane {X : Type*} [TopologicalSpace X] {V : Set X}
    (D : closedBall (0:ℂ) 1 ≃ₜ closure V) (interior : ∀ z,z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V) :
    Nonempty (V ≃ₜ ℂ) := by
  let f : V → ball (0:ℂ) 1 := fun v => ⟨(D.symm ⟨v.1,subset_closure v.2⟩).1,
    (interior _).mpr (by rw [D.apply_symm_apply]; exact v.2)⟩
  let g : ball (0:ℂ) 1 → V := fun z => ⟨(D ⟨z.1,ball_subset_closedBall z.2⟩).1,(interior _).mp z.2⟩
  have fg : ∀ z,f (g z)=z := fun z => by
    apply Subtype.ext
    show (D.symm ⟨(D ⟨z.1,ball_subset_closedBall z.2⟩).1,_⟩).1=z.1
    rw [Subtype.coe_eta,D.symm_apply_apply]
  have gf : ∀ v,g (f v)=v := fun v => by
    apply Subtype.ext
    show (D ⟨(D.symm ⟨v.1,subset_closure v.2⟩).1,_⟩).1=v.1
    rw [Subtype.coe_eta,D.apply_symm_apply]
  have cf : Continuous f := (continuous_subtype_val.comp
    (D.symm.continuous.comp (continuous_inclusion subset_closure))).subtype_mk _
  have cg : Continuous g := (continuous_subtype_val.comp
    (D.continuous.comp (continuous_inclusion ball_subset_closedBall))).subtype_mk _
  let H : V ≃ₜ ball (0:ℂ) 1 := ⟨⟨f,g,gf,fg⟩,cf,cg⟩
  exact ⟨H.trans Homeomorph.unitBall.symm⟩

/-- Green sub-disk data for a topological disk component of an original
smooth helicoid, in the form produced by
`distant_transverse_ball_components_are_disks`. -/
theorem original_closed_disk_green_data (s : OriginalSmoothHelicoid)
    {V : TopologicalSpace.Opens s.carrier} (D : closedBall (0:ℂ) 1 ≃ₜ closure (V : Set s.carrier))
    (interior : ∀ z,z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V) {K : Set s.carrier} (hK : IsCompact K)
    (hKV : K⊆V) :
    ∃ φ n : ℂ → 𝔼,ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧
      (∀ z∈closedBall (0:ℂ) 1,∃ m∈(V : Set s.carrier),φ z=coordinateToEuclidean (s.position m) ∧
        TubeUnitNormalAt s.position m (n z)) ∧
      InjOn φ (sphere (0:ℂ) 1) ∧ (∀ w∈sphere (0:ℂ) 1,fderiv ℝ φ w (w*I)≠0) ∧
      ∀ k∈K,∃ z∈ball (0:ℂ) 1,φ z=coordinateToEuclidean (s.position k) := by
  obtain ⟨T⟩ := tube_disk_homeomorph_plane D interior
  exact original_green_disk_data s T hK hKV

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_disk_homeomorph_plane
#print axioms TwoAxisHelicoid.original_closed_disk_green_data
#print axioms TwoAxisHelicoid.tube_opens_chart_symm
#print axioms TwoAxisHelicoid.tube_opens2_chart_eventually
#print axioms TwoAxisHelicoid.tube_unit_normal_contDiffAt
#print axioms TwoAxisHelicoid.tube_unit_normal_tangent
#print axioms TwoAxisHelicoid.tube_univalent_local_inverse
#print axioms TwoAxisHelicoid.tube_green_disk_data
#print axioms TwoAxisHelicoid.original_green_disk_data
