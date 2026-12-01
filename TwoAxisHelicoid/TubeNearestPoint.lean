import TwoAxisHelicoid.TubeChartShape
import TwoAxisHelicoid.TubeNormalCoordinates
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
Nearest points on an embedded regular surface.

The Euclidean image of a closed embedding is closed, nearest points exist,
and at a nearest point the displacement is orthogonal to the tangent plane
of every regular chart around it; hence it is a multiple of the chart unit
normal.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- A unit normal together with an injective tangent map spans space. -/
theorem tube_frame_surjective {A : ℂ →L[ℝ] 𝔼} (injective : Injective A) {n : 𝔼}
    (unit : ‖n‖=1) (tangent : ∀ v,⟪n,A v⟫=0) (x : 𝔼) : ∃ v,x=A v+⟪n,x⟫•n := by
  let L : (ℂ × ℝ) →L[ℝ] 𝔼 :=
    A.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)+(ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight n
  have apply (v : ℂ) (s : ℝ) : L (v,s)=A v+s•n := by
    simp only [L,_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',ContinuousLinearMap.smulRight_apply]
  have inj : Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    rintro ⟨v,s⟩ hq
    rw [apply] at hq
    have hs : s=0 := by
      have := congrArg (fun y => ⟪n,y⟫) hq
      simp only [inner_add_right,real_inner_smul_right,tangent,real_inner_self_eq_norm_sq,unit,
        inner_zero_right] at this
      linarith
    rw [hs,zero_smul,add_zero] at hq
    have hv : v=0 := injective (by rw [hq,map_zero])
    rw [hv,hs]
    rfl
  have surj : Surjective L :=
    (LinearMap.linearEquivOfInjective (L : (ℂ × ℝ) →ₗ[ℝ] 𝔼) inj
      finrank_complex_prod_real).surjective
  obtain ⟨⟨v,s⟩,hq⟩ := surj x
  rw [apply] at hq
  have hs : ⟪n,x⟫=s := by
    rw [← hq]
    simp only [inner_add_right,real_inner_smul_right,tangent,real_inner_self_eq_norm_sq,unit]
    ring
  exact ⟨v,by rw [hs,hq]⟩

/-- A vector orthogonal to the tangent plane is a multiple of the normal. -/
theorem tube_frame_parallel {A : ℂ →L[ℝ] 𝔼} (injective : Injective A) {n : 𝔼}
    (unit : ‖n‖=1) (tangent : ∀ v,⟪n,A v⟫=0) {x : 𝔼} (orthogonal : ∀ v,⟪x,A v⟫=0) :
    x=⟪n,x⟫•n := by
  obtain ⟨v,hv⟩ := tube_frame_surjective injective unit tangent x
  have h := orthogonal v
  rw [hv,inner_add_left,real_inner_smul_left,tangent,mul_zero,add_zero,
    real_inner_self_eq_norm_sq] at h
  have zero : A v=0 := norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)
  calc x=A v+⟪n,x⟫•n := hv
    _=⟪n,x⟫•n := by rw [zero,zero_add]

variable {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}

theorem tube_surface_isClosed (embedded : IsClosedEmbedding Y) :
    IsClosed (range (coordinateToEuclidean ∘ Y)) := by
  have eq : range (coordinateToEuclidean ∘ Y)=surfaceCartesianEquiv ⁻¹' range Y := by
    ext x
    constructor
    · rintro ⟨m,rfl⟩
      exact ⟨m,(surfaceCartesian_toEuclidean (Y m)).symm⟩
    · rintro ⟨m,hm⟩
      exact ⟨m,by rw [Function.comp_apply,hm,surfaceEuclidean_toCartesian]⟩
  rw [eq]
  exact embedded.isClosed_range.preimage surfaceCartesianEquiv.continuous

theorem tube_surface_isEmbedding (embedded : IsClosedEmbedding Y) :
    IsEmbedding (coordinateToEuclidean ∘ Y) := by
  have hι : IsEmbedding (coordinateToEuclidean : (Fin 3 → ℝ) → 𝔼) :=
    surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding
  exact hι.comp embedded.isEmbedding

/-- First-order condition at a nearest point, in any regular chart. -/
theorem tube_nearest_first_order {e : OpenPartialHomeomorph M ℂ} (hr : RegularImmersionChart Y e)
    {y : 𝔼} {m : M} (hm : m∈e.source)
    (nearest : ∀ m',dist y (coordinateToEuclidean (Y m))≤dist y (coordinateToEuclidean (Y m')))
    (v : ℂ) :
    ⟪y-coordinateToEuclidean (Y m),fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m) v⟫=0 := by
  have hz : e m∈e.target := e.map_source hm
  have center : (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m)=coordinateToEuclidean (Y m) := by
    simp only [Function.comp_apply,e.left_inv hm]
  have dP : HasFDerivAt (coordinateToEuclidean ∘ (Y ∘ e.symm))
      (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m)) (e m) :=
    ((tube_chart_position_contDiffAt hr hz).differentiableAt (by simp)).hasFDerivAt
  have dF := (dP.sub_const y).norm_sq
  have localMin : IsLocalMin (fun w => ‖(coordinateToEuclidean ∘ (Y ∘ e.symm)) w-y‖^2) (e m) := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    have h1 := nearest (e.symm w)
    rw [dist_comm,dist_eq_norm,dist_comm,dist_eq_norm] at h1
    show ‖(coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m)-y‖^2≤
      ‖(coordinateToEuclidean ∘ (Y ∘ e.symm)) w-y‖^2
    rw [center]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have zero := localMin.hasFDerivAt_eq_zero dF
  have applied := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) zero
  simp only [_root_.zero_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,nsmul_eq_mul,center] at applied
  rw [← neg_sub,inner_neg_left]
  push_cast at applied
  linarith

/-- At a nearest point the displacement is normal. -/
theorem tube_nearest_normal_representation {e : OpenPartialHomeomorph M ℂ}
    (hr : RegularImmersionChart Y e) {y : 𝔼} {m : M} (hm : m∈e.source)
    (nearest : ∀ m',dist y (coordinateToEuclidean (Y m))≤dist y (coordinateToEuclidean (Y m'))) :
    y-coordinateToEuclidean (Y m)=
      ⟪euclideanUnitChartNormal (Y ∘ e.symm) (e m),y-coordinateToEuclidean (Y m)⟫•
        euclideanUnitChartNormal (Y ∘ e.symm) (e m) :=
  tube_frame_parallel (tube_chart_position_injective hr (e.map_source hm))
    (tube_chart_normal_unit hr (e.map_source hm)) (tube_chart_normal_tangent hr (e.map_source hm))
    (tube_nearest_first_order hr hm nearest)

/-- Nearest points exist, and they are nearest among all surface points. -/
theorem tube_exists_nearest (embedded : IsClosedEmbedding Y) (nonempty : Nonempty M) (y : 𝔼) :
    ∃ m,infDist y (range (coordinateToEuclidean ∘ Y))=dist y (coordinateToEuclidean (Y m)) ∧
      ∀ m',dist y (coordinateToEuclidean (Y m))≤dist y (coordinateToEuclidean (Y m')) := by
  obtain ⟨m₀⟩ := nonempty
  obtain ⟨q,⟨m,rfl⟩,hq⟩ := (tube_surface_isClosed embedded).exists_infDist_eq_dist
    ⟨_,m₀,rfl⟩ y
  have hq' : infDist y (range (coordinateToEuclidean ∘ Y))=dist y (coordinateToEuclidean (Y m)) :=
    hq
  refine ⟨m,hq',fun m' => ?_⟩
  rw [← hq']
  exact infDist_le_dist_of_mem ⟨m',rfl⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_frame_parallel
#print axioms TwoAxisHelicoid.tube_surface_isClosed
#print axioms TwoAxisHelicoid.tube_surface_isEmbedding
#print axioms TwoAxisHelicoid.tube_nearest_normal_representation
#print axioms TwoAxisHelicoid.tube_exists_nearest
