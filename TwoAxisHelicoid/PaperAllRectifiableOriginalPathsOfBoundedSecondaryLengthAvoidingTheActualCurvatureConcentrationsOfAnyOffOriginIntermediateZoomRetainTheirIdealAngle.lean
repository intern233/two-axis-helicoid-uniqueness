import TwoAxisHelicoid.PaperOnEscapingMovingSpatialWindowsEveryTrueSecondaryRegularBallComponentHasVanishingIdealAngleOscillation
import TwoAxisHelicoid.PaperOriginalBoundedLengthPathsRetainIdealAngle
import TwoAxisHelicoid.PaperTheComplementOfTheGenuineCurvatureConcentrationSetOfAnyTranslatedSecondaryZoomHasUniformTrueAllMaterialCurvatureBoundsOnANeighborhoodOfEachCompactSubset
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold ENNReal NNReal unitInterval

/-- At any regular point of an intermediate zoom around a nonzero primary point, the entire small-ball material component through each middle mark retains one ideal angle. The statement includes the secondary origin when regular. -/
theorem all_regular_secondary_ball_components_at_an_off_origin_primary_core_retain_their_original_ideal_angle
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (l:Ultrafilter ℕ)(a t:ℕ→ℝ)(o:ℕ→E3)(ap:∀i,0<a i)(tp:∀i,0<t i)
    (ashr:Tendsto a (l:Filter ℕ) (𝓝 0))(tshr:Tendsto t (l:Filter ℕ) (𝓝 0))
    {w:E3}(wn:w≠0)(oc:Tendsto o (l:Filter ℕ) (𝓝 w))
    {x:E3}(regular:x∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)):
    let Z:=fun i (p:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position p)-o i)
    ∃D>0,∀ρ>0,ρ≤D→∀ε>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) x<ρ →
       ∀q∈connectedComponentIn ((Z i) ⁻¹' ball x (2*ρ)) p,
         j q∈d.source ∧ dist (d (j q)) (d (j p))<ε := by
  intro Z
  let b:=fun i=>a i/t i
  let F:=fun i (p:E3)=>(t i)⁻¹ • (a i • p-o i)
  let c:=fun i=>(t i)⁻¹ • o i + x
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  have displacement(i:ℕ)(p:E3):dist (b i • p) (c i)=dist (F i p) x:=by
    dsimp only [c,F,b]
    rw [dist_eq_norm,dist_eq_norm,smul_sub,smul_smul,div_eq_inv_mul]
    congr 1
    abel
  obtain ⟨U,uo,xU,B,_,bounds⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_singleton (x:=x)) (fun v hv=>by rwa [mem_singleton_iff.mp hv])
  obtain ⟨A,Ap,ax⟩:=Metric.isOpen_iff.mp uo x (xU (mem_singleton x))
  have window:∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,b i • coordinateToEuclidean (s.position p)∈ball (c i) A →
      surfaceCurvatureScale (fun q=>b i • s.position q) p≤B:=by
    filter_upwards [bounds] with i h p near
    have inside:F i (coordinateToEuclidean (s.position p))∈U:=by
      apply ax
      apply mem_ball.mpr
      rw [←displacement]
      exact mem_ball.mp near
    have ub:=h p inside
    have cb:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 p
    have ca:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 p
    simp only [sub_zero] at ca cb
    change t i*surfaceCurvatureScale (fun q=>a i • s.position q) p≤B at ub
    rw [cb]
    rw [ca] at ub
    convert ub using 1
    dsimp only [b]
    field_simp
  have wp:=norm_pos_iff.mpr wn
  have scale:Tendsto (fun i=>t i*(‖x‖+1)) (l:Filter ℕ) (𝓝 0):=by simpa using tshr.mul_const (‖x‖+1)
  have remote:∀ᶠ i in (l:Filter ℕ),∀p:M,b i • (p:E3)∈ball (c i) 1→‖w‖/4≤‖a i • (p:E3)‖:=by
    filter_upwards [scale.eventually_lt_const (show 0<‖w‖/4 by positivity),
      oc.norm.eventually (lt_mem_nhds (half_lt_self wp))] with i small large p near
    have bound:dist (F i (p:E3)) x<1:=by rw [←displacement];exact mem_ball.mp near
    have sz:‖F i (p:E3)‖≤‖x‖+1:=by linarith only [norm_sub_norm_le (F i (p:E3)) x,show ‖F i (p:E3)-x‖<1 from bound]
    have eq:t i • F i (p:E3)=a i • (p:E3)-o i:=by dsimp only [F];rw [smul_smul,mul_inv_cancel₀ (tp i).ne',one_smul]
    have small':‖a i • (p:E3)-o i‖<‖w‖/4:=by
      rw [←eq,norm_smul,Real.norm_of_nonneg (tp i).le]
      exact (mul_le_mul_of_nonneg_left sz (tp i).le).trans_lt small
    linarith only [norm_le_norm_add_norm_sub (a i • (p:E3)) (o i),small',large]
  obtain ⟨D,Dp,hold⟩:=original_ball_components_in_remote_moving_curvature_windows_have_vanishing_ideal_oscillation s hs j jp normal hS d hd core rp target lim ap ashr b bp c ⟨A,Ap,B,window⟩ (by positivity : 0<‖w‖/4) remote
  refine ⟨D,Dp,?_⟩
  intro ρ ρp fit ε ep
  filter_upwards [hold ρ ρp fit ε ep] with i row p near q member
  have eq:(Z i) ⁻¹' ball x (2*ρ)=(fun q:s.carrier=>b i • coordinateToEuclidean (s.position q)) ⁻¹' ball (c i) (2*ρ):=by
    ext v
    exact (congrArg (·<2*ρ) (displacement i (coordinateToEuclidean (s.position v)))).symm.to_iff
  apply row p _ q (eq ▸ member)
  rw [displacement]
  exact near

/-- The physical length is measured in the secondary units, and the compact path region can meet the secondary origin. Both the path and its underlying material sheet may vary with the original index. -/
theorem all_bounded_secondary_length_original_paths_in_compact_regular_regions_at_a_nonzero_primary_core_retain_their_ideal_angle
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (l:Ultrafilter ℕ)(a t:ℕ→ℝ)(o:ℕ→E3)(ap:∀i,0<a i)(tp:∀i,0<t i)
    (ashr:Tendsto a (l:Filter ℕ) (𝓝 0))(tshr:Tendsto t (l:Filter ℕ) (𝓝 0))
    {w:E3}(wn:w≠0)(oc:Tendsto o (l:Filter ℕ) (𝓝 w))
    {K:Set E3}(compact:IsCompact K)
    (regular:∀x∈K,x∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ))
    (B:ℝ≥0){ε:ℝ}(ep:0<ε):
    let X:=fun i (p:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position p)-o i)
    ∀ᶠ i in (l:Filter ℕ),∀γ:C(unitInterval,s.carrier),eVariationOn (X i ∘ γ) univ≤(B:ℝ≥0∞) →
      (∀t,X i (γ t)∈K) → ∀t v,dist (d (j (γ t))) (d (j (γ v)))<ε:=by
  intro X
  let g:=d ∘ j
  obtain ⟨δ,dp,control⟩:=compact_regular_region_has_uniform_component_oscillation (l:Filter ℕ) X g compact (by
    intro x hx
    obtain ⟨v,vp,row⟩:=all_regular_secondary_ball_components_at_an_off_origin_primary_core_retain_their_original_ideal_angle s hs j jp normal hS d hd core rp target lim l a t o ap tp ashr tshr wn oc (regular x hx)
    exact ⟨v,vp,fun ε hp=>(row v vp le_rfl ε hp).mono (fun i h p near q hq=>(h p near q hq).2)⟩)
  filter_upwards [bounded_speed_paths_have_uniform_small_ideal_oscillation (l:Filter ℕ) X g dp control B (half_pos ep)] with i small γ length inK u v
  have emb:IsEmbedding (X i):=(Homeomorph.smulOfNeZero ((t i)⁻¹) (inv_ne_zero (tp i).ne')).isEmbedding.comp
    ((Homeomorph.subRight (o i)).isEmbedding.comp ((Homeomorph.smulOfNeZero (a i) (ap i).ne').isEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)))
  obtain ⟨f,_,range,lip⟩:=rectifiable_material_path_lipschitz_trace emb γ B length
  have fit(w:unitInterval):X i (f w)∈K:=by
    obtain ⟨z,e⟩:=range ▸ (show f w∈Set.range f from mem_range_self w)
    exact e ▸ inK z
  obtain ⟨z,zt⟩:=(show γ u∈Set.range f from range.symm ▸ mem_range_self u)
  obtain ⟨w,wv⟩:=(show γ v∈Set.range f from range.symm ▸ mem_range_self v)
  have ht:=small f lip fit z
  have hv:=small f lip fit w
  change dist (g (γ u)) (g (γ v))<ε
  rw [←zt,←wv]
  linarith [dist_triangle_right (g (f z)) (g (f w)) (g (f 0))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_regular_secondary_ball_components_at_an_off_origin_primary_core_retain_their_original_ideal_angle
#print axioms TwoAxisHelicoid.Paper.all_bounded_secondary_length_original_paths_in_compact_regular_regions_at_a_nonzero_primary_core_retain_their_ideal_angle
