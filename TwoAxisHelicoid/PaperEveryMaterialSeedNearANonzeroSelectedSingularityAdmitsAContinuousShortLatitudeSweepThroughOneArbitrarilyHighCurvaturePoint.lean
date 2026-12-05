import TwoAxisHelicoid.PaperEveryNearSingularMaterialSeedReachesOneHighCurvatureCoreAndEveryOrientedNormalCapByShortOriginalPathsAtTheChosenScale
import TwoAxisHelicoid.PaperTwoShortMeasuredMaterialPathsFromOneSeedAdmitASingleLipschitzConcatenationRunningThroughThatSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal

/-- One continuous actual material path passes through a single chosen
arbitrarily high-curvature point while sweeping every latitude between
the requested opposite normal caps. Its physical speed and the radius of
its entire image are controlled on the original selected scale. -/
theorem every_near_singular_material_sample_has_a_short_continuous_normal_latitude_sweep_through_one_arbitrarily_high_curvature_point
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (a:ℕ→ℝ) (ap:∀i,0<a i) (shrink:Tendsto a atTop (𝓝 0))
    (x:E3) (nz:x≠0) (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (d ε H:ℝ) (dp:0<d) (ep:0<ε):
    ∃h>0,∀ᶠ i in atTop,
      let X:=fun q=>a i • coordinateToEuclidean (s.position q)
      let Y:=fun q=>a i • s.position q
      let F:=fun q=>N (coordinateToEuclidean (s.position q))
      ∀p:s.carrier,X p∈ball x h → ∃v:s.carrier,HasShortPhysicalPath X p v (d/2) ∧ H<surfaceCurvatureScale Y v ∧
        ∀n:E3,‖n‖=1 → ∃w q:s.carrier,∃γ:Path w q,∃k:ℝ≥0,(k:ℝ)=d ∧ LipschitzWith k (X ∘ γ) ∧
          v∈range γ ∧ (∀t,dist (X (γ t)) (X v)≤d/2) ∧
          dist (F w) (-n)<ε ∧ dist (F q) n<ε ∧
          ∀u∈Icc (-1+ε) (1-ε),∃t:unitInterval,inner ℝ (F (γ t)) n=u:=by
  obtain ⟨h,hp,ev⟩:=every_sample_near_a_nonzero_actual_singularity_reaches_one_high_curvature_seed_and_all_normals_on_short_physical_paths_at_the_same_selected_scale
    s hs normal hS a ap shrink x nz blowup d ε H dp ep
  have nc:Continuous (N ∘ coordinateToEuclidean ∘ s.position):=normal.continuous.comp_continuous
    (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) (fun p=>hs ▸ ⟨p,rfl⟩)
  refine ⟨h,hp,?_⟩
  filter_upwards [ev] with i hi
  intro X Y F p pn
  obtain ⟨v,pv,high,hit⟩:=hi p pn
  refine ⟨v,pv,high,?_⟩
  intro n un
  obtain ⟨w,vw,_,minus⟩:=hit (-n) (by rw [norm_neg,un])
  obtain ⟨q,vq,_,plus⟩:=hit n un
  obtain ⟨γ,k,hk,lk⟩:=vw.reversed
  obtain ⟨η,j,hj,lj⟩:=vq
  obtain ⟨C,ce,velocity⟩:=the_actual_concatenation_of_two_surface_paths_of_bounded_physical_speed_has_at_most_twice_that_speed X γ η hk hj lk lj
  let α:=γ.trans η
  have covers:range α=range γ∪range η:=Path.trans_range _ _
  refine ⟨w,q,α,C,by linarith,velocity,covers ▸ Or.inl γ.target_mem_range,?_,minus,plus,?_⟩
  · intro t
    have y:α t∈range γ∪range η:=covers ▸ mem_range_self t
    rcases y with ⟨u,e⟩|⟨u,e⟩
    · have bound:=lk.dist_le_mul u 1
      change dist (X (γ u)) (X (γ 1))≤(k:ℝ)*dist u 1 at bound
      rw [γ.target,e] at bound
      apply bound.trans
      have dd:dist u 1≤1:=by change |(u:ℝ)-1|≤1;rw [abs_of_nonpos (sub_nonpos.mpr u.property.2)];linarith only [u.property.1]
      exact (mul_le_of_le_one_right k.coe_nonneg dd).trans hk
    · have bound:=lj.dist_le_mul u 0
      change dist (X (η u)) (X (η 0))≤(j:ℝ)*dist u 0 at bound
      rw [η.source,e] at bound
      apply bound.trans
      have dd:dist u 0≤1:=by change |(u:ℝ)-0|≤1;rw [sub_zero,abs_of_nonneg u.property.1];exact u.property.2
      exact (mul_le_of_le_one_right j.coe_nonneg dd).trans hj
  · intro u hu
    let f:=fun y=>inner ℝ (F y) n
    have cf:Continuous f:=nc.inner continuous_const
    have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
    have est(z m:E3)(hh:dist z m<ε):|inner ℝ z n-inner ℝ m n|<ε:=by
      rw [←inner_sub_left]
      have b:=abs_real_inner_le_norm (z-m) n
      rw [un,mul_one] at b;exact b.trans_lt (dist_eq_norm z m ▸ hh)
    have lo:=abs_lt.mp (est (F w) (-n) minus)
    have up:=abs_lt.mp (est (F q) n plus)
    rw [inner_neg_left,nn] at lo
    rw [nn] at up
    have ic:u∈Icc (f w) (f q):=by
      change inner ℝ (F w) n≤u ∧ u ≤ inner ℝ (F q) n
      constructor <;> linarith only [lo.2,up.1,hu.1,hu.2]
    obtain ⟨_,⟨t,rfl⟩,eq⟩:=(isPreconnected_range α.continuous).intermediate_value α.source_mem_range α.target_mem_range cf.continuousOn ic
    exact ⟨t,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_near_singular_material_sample_has_a_short_continuous_normal_latitude_sweep_through_one_arbitrarily_high_curvature_point
