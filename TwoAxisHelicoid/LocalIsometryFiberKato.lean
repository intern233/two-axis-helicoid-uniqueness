import TwoAxisHelicoid.RegularizedSquareSumKato
import TwoAxisHelicoid.LocalDiffeomorphFiberSum
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Operator.GradientPullback

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Bundle Manifold
open scoped Manifold ContDiff Topology BigOperators TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N]

theorem normGradSqFun_eventuallyEq (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {u v : M → ℝ} {x : M} (same : u=ᶠ[𝓝 x] v) :
    normGradSqFun g u x=normGradSqFun g v x := by
  have derivative : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) u x=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) v x := by
    refine (same.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℝ))).trans ?_
    ext w
    rfl
  simp only [normGradSqFun_def,gradFun_def,derivative]

theorem normGradSqFun_tsupport_subset (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (u : M → ℝ) : tsupport (normGradSqFun g u)⊆tsupport u := by
  apply closure_minimal _ isClosed_closure
  intro x nonzero
  by_contra outside
  apply nonzero
  have germ : u=ᶠ[𝓝 x] (fun _ => (0:ℝ)) := notMem_tsupport_iff_eventuallyEq.mp outside
  have derivative : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) u x=0 := by
    simpa only [mfderiv_const,ContinuousLinearMap.comp_zero] using
      germ.mfderiv_eq
        (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℝ))
  exact normGradSqFun_eq_zero_iff.mpr derivative

theorem normGradSqFun_compact (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {u : M → ℝ} (compact : HasCompactSupport u) : HasCompactSupport (normGradSqFun g u) :=
  compact.of_isClosed_subset isClosed_closure (normGradSqFun_tsupport_subset g u)

theorem local_isometry_inverse_branch_gradient
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    {F : M → N} (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (isometric : ∀ x,∀ v w : TangentSpace 𝓘(ℝ,ℂ) x,g.inner x v w=
      h.inner (F x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x w))
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) M N ∞)
    (same : EqOn F Φ Φ.source) {y : N} (target : y∈Φ.target)
    {u : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u) :
    normGradSqFun h (u ∘ Φ.symm) y=normGradSqFun g u (Φ.symm y) := by
  let x := Φ.symm y
  have source : x∈Φ.source := Φ.map_target target
  have value : F x=y := (same source).trans (Φ.right_inv target)
  have branchSmooth : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (u ∘ Φ.symm) y :=
    (smooth _).comp y (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds target))
  have germ : (u ∘ Φ.symm) ∘ F=ᶠ[𝓝 x] u := by
    filter_upwards [Φ.open_source.mem_nhds source] with z hz
    simp only [Function.comp_apply,same hz]
    exact congrArg u (show Φ.symm (Φ z)=z from Φ.left_inv hz)
  have equality := normGradSqFun_eq_of_pullback_inner g h F x
    ((localF x).contMDiffAt.mdifferentiableAt (by simp)) (isometric x)
    ((localF x).mfderivToContinuousLinearEquiv (by simp)).surjective (u ∘ Φ.symm)
    (value.symm ▸ branchSmooth.mdifferentiableAt (by simp))
  rw [normGradSqFun_eventuallyEq g germ,value] at equality
  exact equality.symm

/-- Kato's inequality for the true sum over all inverse branches of an
arbitrary local isometry. Compactness, rather than a finite-sheeted
covering hypothesis, supplies the finite branch representation. -/
theorem local_isometry_fiber_kato [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    {F : M → N} (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (isometric : ∀ x,∀ v w : TangentSpace 𝓘(ℝ,ℂ) x,g.inner x v w=
      h.inner (F x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x w))
    {u : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u)
    (compact : HasCompactSupport u) {δ : ℝ} (positiveδ : 0<δ) (y : N) :
    normGradSqFun h (fun z => Real.sqrt (localDiffeomorphFiberSum F (fun x => u x^2) z+δ^2)-δ) y≤
      localDiffeomorphFiberSum F (normGradSqFun g u) y := by
  classical
  obtain ⟨s,Φ,V,openV,point,target,same,disjoint,cover⟩ :=
    compact_local_diffeomorph_inverse_branches localF compact y
  have squareSupport : Function.support (fun x => u x^2)⊆tsupport u := by
    intro x hx
    apply subset_tsupport u
    intro zero
    simp [zero] at hx
  have squareGerm : (fun z => localDiffeomorphFiberSum F (fun x => u x^2) z)=ᶠ[𝓝 y]
      (fun z => ∑ i∈s,(u ((Φ i).symm z))^2) := by
    filter_upwards [openV.mem_nhds point] with z hz
    exact localDiffeomorphFiberSum_eq_branches s Φ (fun i hi => target i hi hz) same disjoint
      (fun x nz equal => cover x (squareSupport nz) (equal ▸ hz))
  have energy : localDiffeomorphFiberSum F (normGradSqFun g u) y=
      ∑ i∈s,normGradSqFun g u ((Φ i).symm y) :=
    localDiffeomorphFiberSum_eq_branches s Φ (fun i hi => target i hi point) same disjoint
      (fun x nz equal => cover x
        (normGradSqFun_tsupport_subset g u (subset_tsupport _ nz)) (equal ▸ point))
  have regularizedGerm : (fun z => Real.sqrt (localDiffeomorphFiberSum F (fun x => u x^2) z+δ^2)-δ)=ᶠ[𝓝 y]
      (fun z => Real.sqrt ((∑ i∈s,u ((Φ i).symm z)^2)+δ^2)-δ) := by
    filter_upwards [squareGerm] with z hz
    rw [hz]
  rw [normGradSqFun_eventuallyEq h regularizedGerm,energy]
  calc
    _≤∑ i∈s,normGradSqFun h (u ∘ (Φ i).symm) y :=
      regularized_square_sum_kato h s (fun i => u ∘ (Φ i).symm)
        (fun i hi => ((smooth _).comp y ((Φ i).contMDiffOn_invFun.contMDiffAt
          ((Φ i).open_target.mem_nhds (target i hi point)))).mdifferentiableAt (by simp)) positiveδ
    _=_ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact local_isometry_inverse_branch_gradient g h localF isometric (Φ i) (same i)
        (target i hi point) smooth

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_isometry_fiber_kato
