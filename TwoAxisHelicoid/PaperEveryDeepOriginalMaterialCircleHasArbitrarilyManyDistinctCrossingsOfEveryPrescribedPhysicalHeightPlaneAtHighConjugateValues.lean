import TwoAxisHelicoid.PaperEveryFixedPhysicalHeightPlaneHasResidualConormalCentersWithDivergingSignedTurningOnEveryDeepOriginalCollarCircle
import TwoAxisHelicoid.PaperLargeNegativeLogarithmicTurningForcesManyDistinctPositiveRayCrossingsOnTheSameCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- On every sufficiently deep circle of the positive-modulus material
collar, each prescribed physical plane contains arbitrarily many distinct
original points above any prescribed conjugate value. All points escape
every fixed physical ball. There are no exceptional circle radii. -/
theorem every_deep_original_collar_circle_meets_each_exact_physical_height_plane_at_arbitrarily_many_distinct_high_conjugate_points
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀ K : Set M, IsCompact K → ∃ t > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < t → d.symm z ∉ K)
    (t:ℝ)(rt:r<t)(tr:t≤R)(U:E3≃ₗᵢ[ℝ]E3)(v:E3)(H:ℂ→ℂ)
    (hol:AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (realHeight:∀z:ℂ,r<‖z‖→‖z‖<t→(H z).re=(U (d.symm z:E3)-v) 2):
    ∀c A B:ℝ,∀n:ℕ,∀ᶠ ρ:ℝ in 𝓝[>] r,∃q:Fin n→M,Injective q ∧ ∀k,
      q k∈d.source ∧ ‖d (q k)‖=ρ ∧ B<‖(q k:E3)‖ ∧
      (U (q k:E3)-v) 2=c ∧ A<(H (d (q k))).im:=by
  classical
  intro c A B n
  obtain ⟨G,_,gd,angular⟩:=each_fixed_original_physical_height_plane_has_residual_conormal_centers_with_unbounded_negative_angular_turning
    s hs j jp normal hS d rp rR ad target cofinal t rt tr U v H hol realHeight c
  have select(k:Fin n):∃y∈G,y∈Ioo (A+2*(k.val:ℝ)) (A+2*(k.val:ℝ)+1):=
    gd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr (lt_add_one _))
  choose y yg yl using select
  have ay(k:Fin n):A<y k:=by linarith [(yl k).1,Nat.cast_nonneg (α:=ℝ) k.val]
  have inject:Injective y:=by
    intro i k eq
    by_contra ne
    have gap(p q:Fin n)(pq:p.val<q.val):y p<y q:=by
      have a:(p.val:ℝ)+1≤(q.val:ℝ):=by exact_mod_cast pq
      linarith [(yl p).2,(yl q).1]
    rcases lt_or_gt_of_ne (show i.val≠k.val from fun e=>ne (Fin.ext e)) with ik|ki
    · exact (gap i k ik).ne eq
    · exact (gap k i ki).ne eq.symm
  let w(k:Fin n):ℂ:=(c:ℂ)+I*(y k:ℂ)
  choose E count exceptional wind using fun k:Fin n=>angular (y k) (yg k)
  have ready:∀ᶠ ρ:ℝ in 𝓝[>] r,∀k:Fin n,ρ∉E k→
      (circleIntegral (logDeriv (fun z=>H z-w k)) 0 ρ/(2*Real.pi*I)).re < -((n:ℝ)+2):=
    Filter.eventually_all.mpr fun k=>wind k _
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  obtain ⟨b,rb,far⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) B)
    (cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
  filter_upwards [ready,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds rt),nhdsWithin_le_nhds (gt_mem_nhds rb)] with ρ active rρ ρt ρb
  have pos:r<ρ:=rρ
  have samples:∃z:Fin n→ℂ,Injective z ∧ ∀k,‖z k‖=ρ ∧ (H (z k)).re=c ∧ A<(H (z k)).im:=by
    by_cases all:∀k:Fin n,ρ∈E k
    · choose z rad val using fun k=>(exceptional k ρ ⟨pos,ρt⟩).mp (all k)
      refine ⟨z,?_,?_⟩
      · intro i k eq
        apply inject
        have h: w i=w k:=(val i).symm.trans ((congrArg H eq).trans (val k))
        simpa [w] using congrArg Complex.im h
      · intro k
        rw [val k]
        simpa using And.intro (rad k) (ay k)
    · push Not at all
      obtain ⟨k,away⟩:=all
      have nothit(z:ℂ)(hz:z∈sphere 0 ρ):H z-w k≠0:=fun eq=>away
        ((exceptional k ρ ⟨pos,ρt⟩).mpr ⟨z,mem_sphere_zero_iff_norm.mp hz,sub_eq_zero.mp eq⟩)
      have ah:AnalyticOnNhd ℂ (fun z=>H z-w k) (sphere 0 ρ):=by
        intro z hz
        have rad:=mem_sphere_zero_iff_norm.mp hz
        exact (hol z ⟨rad ▸ pos,rad ▸ ρt⟩).sub analyticAt_const
      obtain ⟨z,ij,hit⟩:=negative_logarithmic_turning_forces_many_distinct_positive_imaginary_ray_hits_on_one_circle
        (rp.trans pos) ah nothit n (active k away)
      refine ⟨z,ij,?_⟩
      intro i
      obtain ⟨rad,zero,high⟩:=hit i
      change (H (z i)-w k).re=0 at zero
      change 0<(H (z i)-w k).im at high
      simp only [w,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,add_zero] at zero
      simp only [w,Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re,zero_add] at high
      exact ⟨rad,sub_eq_zero.mp zero,(ay k).trans (sub_pos.mp high)⟩
  obtain ⟨z,ij,hit⟩:=samples
  have inD(k:Fin n):z k∈d.target:=by rw [target];exact ⟨(hit k).1 ▸ pos,(hit k).1 ▸ ρt.trans_le tr⟩
  refine ⟨fun k=>d.symm (z k),fun i k eq=>ij (d.symm.injOn (inD i) (inD k) eq),?_⟩
  intro k
  obtain ⟨rad,height,high⟩:=hit k
  have big:B<‖(d.symm (z k):E3)‖:=lt_of_not_ge (fun e=>far _ (rad ▸ pos) (rad ▸ ρb) (mem_closedBall_zero_iff.mpr e))
  rw [d.right_inv (inD k)]
  exact ⟨d.map_target (inD k),rad,big,(realHeight _ (rad ▸ pos) (rad ▸ ρt)).symm.trans height,high⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_deep_original_collar_circle_meets_each_exact_physical_height_plane_at_arbitrarily_many_distinct_high_conjugate_points

