import TwoAxisHelicoid.ConformalDomainMorrey
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.OpenTarget
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ContMDiff.OpenSubtype

/-!
Quartic almost minimality of the Euclidean area of an actual Morrey disk
of the complete conformal domain metric `δ⁻² g` on `U = {δ > 0}`.

A compactly supported smooth displacement of a Morrey disk is an actual
competitor, so it does not decrease the area of the patch it moves. For
the conformal domain metric the disk is assumed to lie in `{δ = 1}`, where
`δ` is flat to fourth order. The displaced disk then stays in `U` for small
parameters `s`, its conformal area density is `δ⁻²` times the Euclidean
one, and `δ(x + w)⁻² ≤ 1 + O(‖w‖⁴)`. Hence the Euclidean area of the
patch is at most `1 + B s⁴` times the Euclidean area of the displaced
patch.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Manifold Metric MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A smooth competitor that agrees with the extension of a Morrey disk
near every point outside a compact interior patch has at least the area
of the disk on that patch. Its boundary trace and Lipschitz bound are
proved, so it is a genuine competitor in the Morrey minimality. -/
theorem morrey_patch_area_le_of_competitor
    {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {γ : freeLoop M} {u : C(closedDisk,M)}
    (hu : IsMorreyDisk g γ u) {U W : ℂ → M} (hU : SmoothDiskExtension (E := E) u U)
    {N : Set ℂ} (openN : IsOpen N) (inN : closedBall (0:ℂ) 1⊆N)
    (smoothW : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ W N)
    {K : Set ℂ} (compactK : IsCompact K) (inside : K⊆ball (0:ℂ) 1)
    (agree : ∀ z,z∉K → W =ᶠ[𝓝 z] U) :
    riemannianArea g U K≤riemannianArea g W K := by
  obtain ⟨equal,NU,openNU,inNU,smoothU⟩ := hU
  let w : C(closedDisk,M) := ⟨fun z => W z,(smoothW.continuousOn.mono inN).domRestrict⟩
  have extensionW : SmoothDiskExtension (E := E) w W := ⟨fun _ => rfl,N,openN,inN,smoothW⟩
  have trace : diskTrace w=diskTrace u := by
    apply ContinuousMap.ext
    intro θ
    have outside : (diskBoundary θ : ℂ)∉K := by
      intro h
      have small := mem_ball_zero_iff.mp (inside h)
      have normBoundary : ‖(diskBoundary θ : ℂ)‖=1 := Circle.norm_coe _
      linarith
    change W (diskBoundary θ)=u (diskBoundary θ)
    rw [(agree _ outside).self_of_nhds,equal]
  have weakTrace : DiskWeakJordanTrace γ w := by
    obtain ⟨σ,hσ,htrace⟩ := hu.trace
    exact ⟨σ,hσ,trace.trans htrace⟩
  have minimal := hu.minimizesLipschitz w weakTrace (extensionW.lipschitz g)
  rw [riemannianDiskArea_eq_of_extension g u U equal,
    riemannianDiskArea_eq_of_extension g w W (fun _ => rfl)] at minimal
  have integrableU := integrableOn_riemannianAreaDensity_of_contMDiffOn g openNU
    (smoothU.of_le (by simp)) (isCompact_closedBall (0:ℂ) 1) inNU
  have integrableW := integrableOn_riemannianAreaDensity_of_contMDiffOn g openN
    (smoothW.of_le (by simp)) (isCompact_closedBall (0:ℂ) 1) inN
  have subsetK : K⊆closedBall (0:ℂ) 1 := inside.trans ball_subset_closedBall
  have subtractU := setIntegral_sdiff compactK.measurableSet integrableU subsetK
  have subtractW := setIntegral_sdiff compactK.measurableSet integrableW subsetK
  have unchanged : (∫ z in closedBall (0:ℂ) 1\K,riemannianAreaDensity g W z)=
      ∫ z in closedBall (0:ℂ) 1\K,riemannianAreaDensity g U z := by
    apply setIntegral_congr_fun (measurableSet_closedBall.diff compactK.measurableSet)
    intro z hz
    exact riemannianAreaDensity_congr g (agree z hz.2)
  unfold riemannianArea at minimal ⊢
  rw [subtractW,subtractU] at unchanged
  linarith

end General

section Domain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {δ : V → ℝ} (hδ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens V) (hU : ∀ x : V,x∈U ↔ 0<δ x)

/-- The area density of the conformal domain metric is `δ⁻²` times the
Euclidean area density of the underlying map. -/
theorem canonical_domain_area_density (P : ℂ → U) (z : ℂ) :
    riemannianAreaDensity (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) P z=
      (δ (P z))⁻¹^2*riemannianAreaDensity (euclideanMetric (E := V)) (fun w => (P w : V)) z := by
  have restrict := riemannianAreaDensity_restrictOpen (euclideanMetric (E := V)) U P z
  change _=_*riemannianAreaDensity (euclideanMetric (E := V)) (Subtype.val ∘ P) z
  rw [← restrict]
  unfold riemannianAreaDensity tangentTwoJacobian
  rw [canonicalPositiveDomainMetric_inner,canonicalPositiveDomainMetric_inner,
    canonicalPositiveDomainMetric_inner]
  rw [show ∀ a b c : ℝ,(δ (P z : V))⁻¹^2*a*((δ (P z : V))⁻¹^2*b)-((δ (P z : V))⁻¹^2*c)^2=
      ((δ (P z : V))⁻¹^2)^2*(a*b-c^2) from fun a b c => by ring]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]

/-- The reciprocal square of a function bounded below by `1 - a` with
`0 ≤ a < 1/4` is at most `1 + 8a`. -/
theorem inv_sq_le_of_quartic_lower {d a : ℝ} (a0 : 0≤a) (small : a<1/4) (lower : 1-a≤d) :
    d⁻¹^2≤1+8*a := by
  have d0 : 0<d := by linarith
  have sq : (1-a)^2≤d^2 := pow_le_pow_left₀ (by linarith) lower 2
  have key : 1≤(1+8*a)*(1-a)^2 := by
    nlinarith [mul_nonneg a0 (sq_nonneg a),mul_nonneg a0 (by linarith : (0:ℝ)≤1/4-a)]
  rw [inv_pow,inv_le_iff_one_le_mul₀ (pow_pos d0 2)]
  calc (1:ℝ)≤(1+8*a)*(1-a)^2 := key
    _≤(1+8*a)*d^2 := mul_le_mul_of_nonneg_left sq (by linarith)

/-- Quartic almost minimality of the Euclidean area of a Morrey disk of
the conformal domain metric lying in `{δ = 1}`, under a compactly
supported smooth displacement supported in a compact interior patch. -/
theorem canonical_domain_morrey_almost_minimal {C ρ : ℝ} (hρ : 0<ρ)
    (flat : ∀ x : V,δ x=1 → ∀ w : V,‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := V) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    {D : ℂ → V} (smoothD : ContDiff ℝ ∞ D) {K : Set ℂ} (compactK : IsCompact K)
    (insideK : K⊆ball (0:ℂ) 1) (supportD : tsupport D⊆K) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      riemannianArea (euclideanMetric (E := V)) (fun z => (Q z : V)) K≤
        (1+B*s^4)*riemannianArea (euclideanMetric (E := V)) (fun z => (Q z : V)+s • D z) K := by
  classical
  obtain ⟨_,N,openN,inN,smoothQ⟩ := id hQ
  have smoothVal : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ (fun z => (Q z : V)) N :=
    contMDiff_subtype_val.comp_contMDiffOn smoothQ
  have compactD : HasCompactSupport D := compactK.of_isClosed_subset (isClosed_tsupport D) supportD
  obtain ⟨R,hR⟩ := smoothD.continuous.bounded_above_of_compact_support compactD
  have C0 : 0≤ max C 0 := le_max_right _ _
  have insideK' : K⊆closedBall (0:ℂ) 1 := insideK.trans ball_subset_closedBall
  refine ⟨8*max C 0*R^4,mul_nonneg (mul_nonneg (by norm_num) C0) (by positivity),?_⟩
  have small1 : ∀ᶠ s in 𝓝 (0:ℝ), |s| * R<ρ := by
    have t : Tendsto (fun s : ℝ => |s| * R) (𝓝 0) (𝓝 ( |0| * R)) :=
      (continuous_abs.mul continuous_const).tendsto 0
    rw [abs_zero,zero_mul] at t
    exact t.eventually (gt_mem_nhds hρ)
  have small2 : ∀ᶠ s in 𝓝 (0:ℝ),max C 0*( |s| * R)^4<1/4 := by
    have t : Tendsto (fun s : ℝ => max C 0*( |s| * R)^4) (𝓝 0) (𝓝 (max C 0*( |0| * R)^4)) :=
      (continuous_const.mul ((continuous_abs.mul continuous_const).pow 4)).tendsto 0
    rw [abs_zero,zero_mul,zero_pow (by norm_num : (4:ℕ)≠0),mul_zero] at t
    exact t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  filter_upwards [small1,small2] with s h1 h2
  obtain ⟨a,ha⟩ : ∃ a : ℝ,a=max C 0*( |s| * R)^4 := ⟨_,rfl⟩
  have a0 : 0≤a := by
    rw [ha]
    exact mul_nonneg C0 (by positivity)
  have a1 : a<1/4 := by
    rw [ha]
    exact h2
  have aEq : 8*max C 0*R^4*s^4=8*a := by
    have habs : |s|^4=s^4 := by
      rw [pow_abs]
      exact abs_of_nonneg (by positivity)
    rw [ha,mul_pow,habs]
    ring
  have lower (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) : 1-a≤δ ((Q z : V)+s • D z) := by
    have hnorm : ‖s • D z‖≤ |s| * R := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hR z) (abs_nonneg s)
    have hf := flat (Q z) (core z hz) (s • D z) (hnorm.trans h1.le)
    have bound : C*‖s • D z‖^4≤a := by
      rw [ha]
      calc C*‖s • D z‖^4≤ max C 0*‖s • D z‖^4 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _≤ max C 0*( |s| * R)^4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 4) C0
    linarith
  have positive (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) : 0<δ ((Q z : V)+s • D z) := by
    have := lower z hz
    linarith
  have factor (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) :
      (δ ((Q z : V)+s • D z))⁻¹^2≤1+8*max C 0*R^4*s^4 := by
    rw [aEq]
    exact inv_sq_le_of_quartic_lower a0 a1 (lower z hz)
  -- The displaced disk, as an actual map into `U` near the closed disk.
  let W : ℂ → U := fun z => if h : (Q z : V)+s • D z∈U then ⟨_,h⟩ else Q z
  have smoothMoved : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ (fun z => (Q z : V)+s • D z) N :=
    smoothVal.add ((smoothD.const_smul s).contMDiff.contMDiffOn)
  let N' := N∩(fun z => (Q z : V)+s • D z)⁻¹' (U : Set V)
  have openN' : IsOpen N' := smoothMoved.continuousOn.isOpen_inter_preimage openN U.isOpen
  have inN' : closedBall (0:ℂ) 1⊆N' := fun z hz => ⟨inN hz,(hU _).mpr (positive z hz)⟩
  have valW (z : ℂ) (hz : z∈N') : (W z : V)=(Q z : V)+s • D z := by
    have hmem : (Q z : V)+s • D z∈U := hz.2
    have hW : W z=⟨(Q z : V)+s • D z,hmem⟩ := dite_eq_left hmem
    rw [hW]
  have smoothW : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ W N' := by
    rw [← DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff U W N']
    exact (smoothMoved.mono inter_subset_left).congr (fun z hz => valW z hz)
  have agree (z : ℂ) (hz : z∉K) : W =ᶠ[𝓝 z] Q := by
    have outside : z∉tsupport D := fun h => hz (supportD h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with w hw
    have hw' : D w=0 := hw
    have mem : (Q w : V)+s • D w∈U := by
      rw [hw',smul_zero,add_zero]
      exact (Q w).2
    apply Subtype.ext
    have hW : W w=⟨(Q w : V)+s • D w,mem⟩ := dite_eq_left mem
    rw [hW]
    show (Q w : V)+s • D w=(Q w : V)
    rw [hw',smul_zero,add_zero]
  have minimal := morrey_patch_area_le_of_competitor hq hQ openN' inN' smoothW compactK insideK
    agree
  -- Comparison of the conformal and Euclidean areas.
  have baseEq : riemannianArea (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
      Q K=riemannianArea (euclideanMetric (E := V)) (fun z => (Q z : V)) K := by
    unfold riemannianArea
    apply setIntegral_congr_fun compactK.measurableSet
    intro z hz
    rw [canonical_domain_area_density hδ U hU Q z,core z (insideK' hz)]
    norm_num
  have integrableMoved : IntegrableOn
      (riemannianAreaDensity (euclideanMetric (E := V)) (fun z => (Q z : V)+s • D z)) K :=
    integrableOn_riemannianAreaDensity_of_contMDiffOn _ openN (smoothMoved.of_le (by simp))
      compactK (insideK'.trans inN)
  have integrableW : IntegrableOn
      (riemannianAreaDensity (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
        W) K :=
    integrableOn_riemannianAreaDensity_of_contMDiffOn _ openN' (smoothW.of_le (by simp))
      compactK (insideK'.trans inN')
  have movedLe : riemannianArea (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU)
      W K≤(1+8*max C 0*R^4*s^4)*
        riemannianArea (euclideanMetric (E := V)) (fun z => (Q z : V)+s • D z) K := by
    unfold riemannianArea
    rw [← integral_const_mul]
    apply setIntegral_mono_on integrableW (Integrable.const_mul integrableMoved _)
      compactK.measurableSet
    intro z hz
    have zN' := inN' (insideK' hz)
    have germ : (fun w => (W w : V)) =ᶠ[𝓝 z] fun w => (Q w : V)+s • D w := by
      filter_upwards [openN'.mem_nhds zN'] with w hw
      exact valW w hw
    rw [canonical_domain_area_density hδ U hU W z,valW z zN',
      riemannianAreaDensity_congr _ germ]
    exact mul_le_mul_of_nonneg_right (factor z (insideK' hz))
      (riemannianAreaDensity_nonneg _ _ _)
  calc riemannianArea (euclideanMetric (E := V)) (fun z => (Q z : V)) K
      =riemannianArea (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) Q K :=
        baseEq.symm
    _≤riemannianArea (canonicalPositiveDomainMetric (euclideanMetric (E := V)) hδ U hU) W K :=
        minimal
    _≤_ := movedLe

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.morrey_patch_area_le_of_competitor
#print axioms TwoAxisHelicoid.canonical_domain_area_density
#print axioms TwoAxisHelicoid.inv_sq_le_of_quartic_lower
#print axioms TwoAxisHelicoid.canonical_domain_morrey_almost_minimal
