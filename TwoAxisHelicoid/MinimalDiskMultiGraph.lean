import TwoAxisHelicoid.ThinSlabConformalDisk
import TwoAxisHelicoid.CM2Thm04Assembly

/-!
# Multivalued graphs on actual embedded ball disks

The input below is an actual disk, not a postulated conformal parameter or
Riemannian metric.  The auxiliary `ThinSlabVerticalDisk` package is used with
an arbitrary slab constant: there is no smallness assumption on that constant.
In particular a disk cut out by a ball of radius `2*r` has the trivial constant
`2`.  No direction at infinity or asymptotic helicoid is assumed or selected.
The output rotation is supplied by the proved CM II theorem itself.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Topology Function Bundle Manifold InnerProductSpace Matrix
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- CM II on the actual disk, with all isothermal, metric, normal, properness
and intrinsic-ball inputs constructed internally. The sphere surrounding the
disk can be much larger than the curvature-controlled ball. -/
theorem minimal_ball_disk_multigraph {Ω ε : ℝ} {N : ℕ}
    (ωp : 1 < Ω) (εp : 0 < ε) (Np : 0 < N) :
    ∃ C lo hi : ℝ, 1 ≤ C ∧ 0 < lo ∧ lo ≤ hi ∧ Ω * hi < 1 ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ) (V : Set M)
        (r β : ℝ) (_d : ThinSlabVerticalDisk M Y V r β) (p : M) (r₀ : ℝ),
        p ∈ V → Y p = 0 → 0 < r₀ → 3*r₀ < 2*r →
        2 * surfaceCurvatureScale Y p ^ 2 = C ^ 2 / r₀ ^ 2 →
        (∀ q ∈ V, dist (coordinateToEuclidean (Y q)) 0 ≤ r₀ →
          surfaceCurvatureScale Y q ≤ 2 * surfaceCurvatureScale Y p) →
        ∃ (ρ : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
          (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          0 < ρ ∧ ρ < r₀/Ω ∧ ρ ∈ Icc (lo*r₀) (hi*r₀) ∧
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u ρ (Ω*ρ) α N ε ∧
          InjOn Ψ (almostFlatLogRegion ρ (Ω*ρ) α N) ∧
          MapsTo Ψ (almostFlatLogRegion ρ (Ω*ρ) α N) V ∧
          ∃ w ∈ almostFlatLogRegion ρ (Ω*ρ) α N, |u w| ≤ 4*ρ := by
  obtain ⟨C,lo,hi,C1,lop,lohi,upper,CM⟩ := cm2_theorem_0_4.{0} ωp εp Np
  refine ⟨C,lo,hi,C1,lop,lohi,upper,?_⟩
  intro M _ _ _ _ Y V r β d p r₀ pin center rp margin value control
  let V₀ : TopologicalSpace.Opens M := ⟨V,d.openV⟩
  obtain ⟨home,S,normal,complexMan,realMan,sigma,conn,tangentT2,g,
    embedded,smooth,isometric,regular,minimal,conformal,
    normalContinuous,normalUnit,normalPerp,curvature,proper,compact,_⟩ :=
      thin_slab_conformal_disk_structure d
  let : ChartedSpace ℂ V₀ := S
  let : IsManifold 𝓘(ℂ,ℂ) ω V₀ := complexMan
  let : IsManifold 𝓘(ℝ,ℂ) ∞ V₀ := realMan
  let : SigmaCompactSpace V₀ := sigma
  let : PreconnectedSpace V₀ := conn
  let : T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀) := tangentT2
  let p₀ : V₀ := ⟨p,pin⟩
  let Y₀ : V₀ → Fin 3 → ℝ := fun q => Y q.1
  have centered : Y₀ p₀ = 0 := center
  have pointValue : -2 * surfaceGaussianCurvature g p₀ = C ^ 2 / r₀ ^ 2 := by
    have h := minimal_nonpos_curv_scale_sq g smooth isometric regular minimal p₀
    rw [curvature p₀] at h
    change surfaceCurvatureScale Y p ^ 2 = -surfaceGaussianCurvature g p₀ at h
    linarith
  have closed : IsClosed (range Y₀ ∩ closedBall (Y₀ p₀) r₀) := by
    refine proper p₀ rp.le ?_
    change dist (coordinateToEuclidean (Y p)) 0 + 2*r₀ < 2*r
    rw [center,map_zero,dist_self,zero_add]
    linarith
  have bounded (q : V₀)
      (near : dist (coordinateToEuclidean (Y₀ q)) (coordinateToEuclidean (Y₀ p₀)) ≤ r₀) :
      -2 * surfaceGaussianCurvature g q ≤ 4 * C ^ 2 / r₀ ^ 2 := by
    rw [centered,map_zero] at near
    have bound := control q.1 q.2 near
    have square := pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative Y q.1) bound 2
    have h := minimal_nonpos_curv_scale_sq g smooth isometric regular minimal q
    rw [curvature q] at h
    rw [show 4 * C ^ 2 / r₀ ^ 2 = 4 * (C ^ 2 / r₀ ^ 2) by ring, ← value]
    nlinarith only [square,h]
  have compactBall : IsCompact {q : V₀ | riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (3*r₀)} := by
    refine compact p₀ (by positivity) ?_
    change dist (coordinateToEuclidean (Y p)) 0 + 3*r₀ < 2*r
    simpa only [center,map_zero,dist_self,zero_add] using margin
  obtain ⟨ρ,T,Ψ,u,α,ρp,ρsmall,ρbounds,graph,injective,⟨w₀,hw₀,hdist⟩⟩ :=
    CM V₀ g Y₀ normal p₀ rp embedded smooth isometric regular minimal conformal home
      normalContinuous normalUnit normalPerp centered pointValue closed bounded compactBall
  have anchor : |u w₀| ≤ 4*ρ := by
    have hed : edist (coordinateToEuclidean (Y₀ p₀)) (coordinateToEuclidean (Y₀ (Ψ w₀))) ≤
        ENNReal.ofReal (4*ρ) := by
      let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : V₀ → Type _) := ⟨g.toRiemannianMetric⟩
      have hle := edist_le_riemannianEDist_of_differential_bound
        ((coordinateToEuclidean.contDiff.contMDiff.comp smooth).of_le (by simp))
        (fun z v => by
          change ‖mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y₀) z v‖ ≤ ‖v‖
          rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]
          have eq : ⟪mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y₀) z v,
              mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y₀) z v⟫ = g.inner z v v := by
            rw [← isometric z v v]; rfl
          rw [eq]; rfl) p₀ (Ψ w₀)
      exact hle.trans hdist
    rw [edist_comm,edist_dist] at hed
    have normBound : ‖coordinateToEuclidean (Y₀ (Ψ w₀))‖ ≤ 4*ρ := by
      have distBound := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4*ρ)).mp hed
      simpa only [centered,map_zero,dist_zero_right] using distBound
    have normSquare : ‖coordinateToEuclidean (Y₀ (Ψ w₀))‖ ^ 2 =
        (Real.exp w₀.re) ^ 2 + u w₀ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp,star_trivial,← graph.orthogonal,graph.graph w₀ hw₀]
      simp only [dotProduct,Fin.sum_univ_three,logarithmicGraph,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val,Complex.exp_re,Complex.exp_im]
      nlinarith only [Real.cos_sq_add_sin_sq w₀.im]
    have square := pow_le_pow_left₀ (norm_nonneg _) normBound 2
    rw [normSquare] at square
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 4*ρ)).mp
    rw [sq_abs]
    nlinarith only [square,sq_nonneg (Real.exp w₀.re)]
  refine ⟨ρ,T,(fun w => (Ψ w).1),u,α,ρp,ρsmall,ρbounds,?_,?_,
    (fun w _ => (Ψ w).2),w₀,hw₀,anchor⟩
  · refine ⟨graph.orthogonal,continuous_subtype_val.comp_continuousOn graph.continuous,
      graph.graph,graph.smooth,graph.minimal,graph.gradient,?_⟩
    intro w hw
    have h := graph.curvature w hw
    rwa [curvature (Ψ w)] at h
  · exact fun x hx y hy eq => injective hx hy (Subtype.ext eq)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.minimal_ball_disk_multigraph
