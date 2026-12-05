import TwoAxisHelicoid.PaperEveryGenuineSpiralColumnOfRankGreaterThanOneForcesBothPositiveAndNegativeProportionalHeightExcursionsInEachSmallPrescribedSphericalShellOfTheSameOriginalMaterialDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem every_non_simple_genuine_spiral_column_has_a_universally_proportional_two_sided_transverse_excursion_in_its_own_blowdown_support_at_every_small_prescribed_concentric_spherical_shell
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c):
    ∃(d e:ℝ)(j:ℕ),0<d ∧ (e=1 ∨ e= -1) ∧ Odd j ∧
      (∀r∈Ioc (0:ℝ) d,HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e j) ∧
      (j=1 ∨ ∀ρ∈Ioc (0:ℝ) d,∀σ:ℝ,(σ=1 ∨ σ= -1) → ∃x∈L,dist x z∈Icc (7*ρ/4) (15*ρ/8) ∧
        (otherHalfLemmaBHMax 1/8)*ρ≤σ*(inner ℝ x m-c)):=by
  have zn:=norm_pos_iff.mpr nz
  obtain ⟨b,d,e,j,_,_,dp,sg,odd,owner,shell⟩:=at_every_genuine_nonzero_spiral_column_either_the_actual_material_return_rank_is_one_or_every_prescribed_small_spherical_shell_contains_material_with_both_signs_of_proportional_height_in_the_same_near_core_disk s normal finer shr A sing regular hits miss nz zs level flat (by positivity:0<‖z‖/32) (by linarith only [zn])
  refine ⟨d,e,j,dp,sg,odd,owner,?_⟩
  rcases shell with simple|wide
  · exact Or.inl simple
  right
  intro ρ hr σ dir
  have coeff:otherHalfLemmaBHMax ρ/8=(otherHalfLemmaBHMax 1/8)*ρ:=by unfold otherHalfLemmaBHMax otherHalfLemmaBRg otherHalfLemmaBRs;ring
  let K:=(closedBall z (15*ρ/8)) ∩ {x:E3|7*ρ/4≤dist x z ∧ (otherHalfLemmaBHMax 1/8)*ρ≤σ*(inner ℝ x m-c)}
  have heightC:Continuous (fun x:E3=>σ*(inner ℝ x m-c)):=by fun_prop
  have compact:IsCompact K:=(isCompact_closedBall z _).inter_right ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter (isClosed_le continuous_const heightC))
  by_contra! no
  let Z:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let P:=fun i x=>∀q:s.carrier,Z i q≠x
  have outside(x:E3)(qx:x∈K):∃r>0,∀ᶠ i in (l:Filter ℕ),∀y∈ball x r,P i y:=by
    have ex:x∉L:=fun hl=>(no x hl ⟨qx.2.1,mem_closedBall.mp qx.1⟩).not_ge qx.2.2
    obtain ⟨V,vh,out⟩:=miss x ex
    obtain ⟨r,rp,inc⟩:=Metric.mem_nhds_iff.mp vh
    refine ⟨r,rp,?_⟩
    filter_upwards [finer out] with i absent
    intro y hy q eq
    apply absent q
    change Z i q∈V
    rw [eq];exact inc hy
  obtain ⟨U,_,inc,absent⟩:=compact_eventual_physical_neighborhood compact P outside
  obtain ⟨i,⟨⟨p,near⟩,epochs⟩,void⟩:=((wide ρ hr).and absent).exists
  obtain ⟨_,_,_,_,_,pair⟩:=epochs p near
  obtain ⟨q,_,rad,lift⟩:=pair σ dir
  have belongs:Z i q∈K:=⟨mem_closedBall.mpr rad.2.le,rad.1.le,coeff.symm ▸ lift.le⟩
  exact void (Z i q) (inc belongs) q rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_non_simple_genuine_spiral_column_has_a_universally_proportional_two_sided_transverse_excursion_in_its_own_blowdown_support_at_every_small_prescribed_concentric_spherical_shell
