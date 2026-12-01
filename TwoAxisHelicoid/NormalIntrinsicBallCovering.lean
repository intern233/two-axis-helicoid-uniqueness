import TwoAxisHelicoid.NormalIntrinsicBallInjective
import TwoAxisHelicoid.SimplyConnectedCovering
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Exponential.Hadamard

/-!
# Normal intrinsic balls on complete surfaces from simple connectivity

On a connected surface all of whose closed intrinsic balls around `p` are compact (a complete
surface, by Hopf–Rinow) and whose curvature is nonpositive, `exp_p : ℂ → M` is a covering map
(`normal_intrinsic_ball_exp_isCoveringMap`, Cartan–Hadamard): it is a local diffeomorphism (no
conjugate points), onto (short curves lift), and every smooth path lifts from every point of the
fibre, because the Gauss lemma bounds `|η(t)| - |η(0)|` by the length of the path. The proof is
the one of `GC.Geometry.framedExpMap_isCoveringMap_of_nonpos`, with compact balls in place of the
`CompleteSpace` instance.

* `normal_intrinsic_ball_of_simply_connected_subset`: if moreover `B_r(p)` lies in a simply
  connected open set `V`, the inclusion `V ↪ M` lifts through `exp_p` with `p ↦ 0`; the lift
  inverts `exp_p` along radial segments, so `exp_p` is injective on `D_r` and `B_r(p)` is a normal
  intrinsic ball (CM's "`B_r(p)` is a disk").
* `normal_intrinsic_ball_of_simply_connected_space`: a complete simply connected surface with
  `K ≤ 0` has every intrinsic ball normal (`exp_p` is bijective).

Without completeness this covering argument does not apply. The truncated map
`exp_p : D_R → B_R(p)` need not be a covering map even when `B̄_R(p)` is compact: on the flat
cylinder of circumference `2π` with `π < R < 2π`, the fibre over `(π, 0)` has two points and the
fibre over `p` has one. For an incomplete simply connected surface, injectivity of `exp_p` rests on
Gauss–Bonnet (a geodesic loop or bigon would bound a disk of positive total curvature), which is
not formalized here. In that case `normal_intrinsic_ball_of_injOn` reduces the normal-ball property
to injectivity alone.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- **Cartan–Hadamard covering.** If every closed intrinsic ball around `p` is compact and the
curvature is nonpositive, `exp_p : ℂ → M` is a covering map. -/
theorem normal_intrinsic_ball_exp_isCoveringMap
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (proper : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) :
    IsCoveringMap (framedExpMap g p) := by
  have hdom : ∀ z : ℂ, normalFrame g p z ∈ expDomain g p := fun z =>
    framed_exp_domain_of_compact_distance_ball g p (proper (‖z‖ + 1))
      (mem_ball_zero_iff.mpr (by linarith))
  have hlocU : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) univ :=
    (finite_exponential_metric_data g p isOpen_univ (fun z _ => hdom z) nonpositive).2.2.2.2
  have hloc : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr hlocU
  have hsurj : Surjective (framedExpMap g p) := by
    intro x
    let := intrinsicSurfaceMetric g
    have hd : riemannianEDistOf g p x < ENNReal.ofReal (dist p x + 1) := by
      rw [← intrinsicSurfaceMetric_edist, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    obtain ⟨z, -, hz⟩ := normal_intrinsic_ball_exists_preimage g p (proper (dist p x + 1))
      nonpositive le_rfl hd
    exact ⟨z, hz⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have metricNorm (x : M) (v : TangentSpace 𝓘(ℝ,ℂ) x) :
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  refine isCoveringMap_of_forall_smooth_path_lift (I := 𝓘(ℝ,ℂ)) hloc.isLocalHomeomorph hsurj ?_
  intro γ hγ z hz
  have hγ1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 1) := hγ.of_le (by simp)
  have hfin : Manifold.pathELength 𝓘(ℝ,ℂ) γ 0 1 ≠ ⊤ := by
    rw [Geodesic.pathELength_eq_arcLength_of_enorm_eq (I := 𝓘(ℝ,ℂ)) g zero_le_one
      ((Geodesic.speedSqrt_integrableOn_Icc_of_C1 (I := 𝓘(ℝ,ℂ)) g zero_le_one hγ1).mono_set
        Ioo_subset_Icc_self) (fun t _ => metricNorm _ _)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨L, hL, eqL⟩ : ∃ L : ℝ, 0 ≤ L ∧ Manifold.pathELength 𝓘(ℝ,ℂ) γ 0 1 = ENNReal.ofReal L :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin).symm⟩
  have hfence : ∀ {t : ℝ}, t ∈ Icc (0:ℝ) 1 → ∀ {η : ℝ → ℂ},
      isLiftOn (framedExpMap g p) γ univ z 0 t η → η t ∈ closedBall (0:ℂ) (‖z‖ + L) := by
    intro t ht η hη
    have hηcd : ContDiffOn ℝ 1 η (Icc 0 t) :=
      hη.contDiffOn hlocU (hγ1.mono (Icc_subset_Icc le_rfl ht.2))
    have hlen := norm_sub_le_pathELength_framedExpMap g metricNorm p ht.1 hηcd
      (fun s _ => hdom (η s))
    have hcongr : Manifold.pathELength 𝓘(ℝ,ℂ) (framedExpMap g p ∘ η) 0 t =
        Manifold.pathELength 𝓘(ℝ,ℂ) γ 0 t :=
      Manifold.pathELength_congr (fun s hs => (hη.2.2 s hs).2)
    have hmono : Manifold.pathELength 𝓘(ℝ,ℂ) γ 0 t ≤ Manifold.pathELength 𝓘(ℝ,ℂ) γ 0 1 :=
      Manifold.pathELength_mono le_rfl ht.2
    rw [hcongr, hη.2.1] at hlen
    have hle : ENNReal.ofReal (‖η t‖ - ‖z‖) ≤ ENNReal.ofReal L :=
      (hlen.trans hmono).trans eqL.le
    rw [ENNReal.ofReal_le_ofReal_iff hL] at hle
    rw [mem_closedBall, dist_zero_right]
    linarith
  obtain ⟨η, hη⟩ := isLiftOn.exists_of_compact (F := framedExpMap g p) (γ := γ) (U := univ)
    (e₀ := z) zero_le_one isOpen_univ hlocU hγ.continuousOn (mem_univ z) hz
    (isCompact_closedBall _ _) (subset_univ _) hfence
  exact ⟨η, hη.1, hη.2.1, fun t ht => (hη.2.2 t ht).2⟩

/-- On a complete simply connected surface with `K ≤ 0`, `exp_p : ℂ → M` is bijective. -/
theorem normal_intrinsic_ball_exp_bijective [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (proper : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) :
    Bijective (framedExpMap g p) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  exact connected_covering_simply_connected_bijective
    (normal_intrinsic_ball_exp_isCoveringMap g p proper nonpositive) 0

/-- **Every intrinsic ball of a complete simply connected surface with `K ≤ 0` is normal.** -/
theorem normal_intrinsic_ball_of_simply_connected_space [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (proper : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) (r : ℝ) :
    IsNormalIntrinsicBall g p r :=
  normal_intrinsic_ball_of_injOn g p (proper r) nonpositive le_rfl
    (fun _ _ _ _ same => (normal_intrinsic_ball_exp_bijective g p proper nonpositive).1 same)

/-- **A disk ball of a complete surface is normal.** If every closed intrinsic ball around `p` is
compact, `K ≤ 0`, and `B_r(p)` lies in a simply connected open set `V`, then `B_r(p)` is a normal
intrinsic ball. The lift of `V ↪ M` through the covering `exp_p` (with `p ↦ 0`) inverts `exp_p`
on `D_r`. -/
theorem normal_intrinsic_ball_of_simply_connected_subset
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (proper : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {r : ℝ} {V : Set M} (hV : IsOpen V) [SimplyConnectedSpace V]
    (inside : {x | riemannianEDistOf g p x < ENNReal.ofReal r} ⊆ V) :
    IsNormalIntrinsicBall g p r := by
  have cov := normal_intrinsic_ball_exp_isCoveringMap g p proper nonpositive
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  have : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  have domain : ∀ z ∈ ball (0:ℂ) r, normalFrame g p z ∈ expDomain g p := fun z hz =>
    framed_exp_domain_of_compact_distance_ball g p (proper r) hz
  apply normal_intrinsic_ball_of_injOn g p (proper r) nonpositive le_rfl
  intro z₁ h₁ z₂ h₂ same
  have rpos : 0 < r := lt_of_le_of_lt (norm_nonneg z₁) (mem_ball_zero_iff.mp h₁)
  have origin : framedExpMap g p 0 = p := by
    simp only [framedExpMap_apply, map_zero, expMap_zero]
  have pV : p ∈ V := inside (show riemannianEDistOf g p p < ENNReal.ofReal r by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr rpos)
  obtain ⟨F, ⟨F0, Flift⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(V, M)) ⟨p, pV⟩ 0 origin
  have inBall (w : ℂ) (hw : w ∈ ball (0:ℂ) r) : framedExpMap g p w ∈ V :=
    inside ((finite_exponential_distance_le_norm g p domain hw).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff rpos).mpr (mem_ball_zero_iff.mp hw)))
  have recover (z : ℂ) (hz : z ∈ ball (0:ℂ) r) (h : framedExpMap g p z ∈ V) :
      F ⟨framedExpMap g p z, h⟩ = z := by
    let σ : unitInterval → V := fun t =>
      ⟨framedExpMap g p ((t:ℝ) • z),
        inBall _ (smul_mem_centered_ball_of_mem_unit_interval hz t.2)⟩
    have lineC : Continuous fun t : unitInterval => (t:ℝ) • z :=
      continuous_subtype_val.smul continuous_const
    have σc : Continuous σ := (cov.continuous.comp lineC).subtype_mk _
    have eq : (F ∘ σ) = fun t : unitInterval => (t:ℝ) • z := by
      refine cov.eq_of_comp_eq (F.continuous.comp σc) lineC ?_ 0 ?_
      · funext t
        exact congrFun Flift (σ t)
      · have σ0 : σ 0 = ⟨p, pV⟩ := Subtype.ext (show framedExpMap g p ((0:ℝ) • z) = p by
          rw [zero_smul, origin])
        show F (σ 0) = (0:ℝ) • z
        rw [σ0, F0, zero_smul]
    have at1 : F (σ 1) = (1:ℝ) • z := congrFun eq 1
    have σ1 : σ 1 = ⟨framedExpMap g p z, h⟩ := Subtype.ext
      (show framedExpMap g p ((1:ℝ) • z) = framedExpMap g p z by rw [one_smul])
    rw [σ1, one_smul] at at1
    exact at1
  have m₁ := inBall z₁ h₁
  have m₂ := inBall z₂ h₂
  rw [← recover z₁ h₁ m₁, ← recover z₂ h₂ m₂]
  exact congrArg F (Subtype.ext same)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_intrinsic_ball_exp_isCoveringMap
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_exp_bijective
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_of_simply_connected_space
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_of_simply_connected_subset
