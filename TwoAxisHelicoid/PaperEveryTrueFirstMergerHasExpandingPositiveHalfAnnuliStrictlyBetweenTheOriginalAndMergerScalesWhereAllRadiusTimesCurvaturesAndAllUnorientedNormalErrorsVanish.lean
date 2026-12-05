import TwoAxisHelicoid.PaperAtOneOrdinaryIntermediateMagnificationOfEveryTrueFirstMergerAllOriginalCurvaturesVanishAndAllNormalLinesConvergeUniformlyOnTheEntireSignedClosedHalfspaceAwayFromTheOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- On increasingly wide half annuli between the compact core and the
original merger scale, every actual radius-times-curvature and every
unoriented normal error is uniformly small, even at moving radii. -/
theorem FirstMergerRawBlowdown.one_ordinary_sequence_has_expanding_half_annuli_of_uniformly_vanishing_original_radius_times_curvature_strictly_between_the_core_and_merger_scales
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun k:ℕ=>(k:ℝ)+1
    ∃(j:ℕ→ℕ)(b:ℕ→ℝ)(σ:ℝ)(p:ℕ→s.carrier),Tendsto j atTop atTop ∧
      (∀k,0<b k) ∧ (σ=1 ∨ σ= -1) ∧
      Tendsto (fun k=>W k*b k) atTop (𝓝 0) ∧
      Tendsto (fun k=>W k*(a (j k)/b k)) atTop (𝓝 0) ∧
      (∀k,b k • X (p k)=σ • m) ∧
      ∀k q,(W k)⁻¹≤‖b k • X q‖→‖b k • X q‖≤W k→0≤σ*inner ℝ (X q) m→
        ‖X q‖*surfaceCurvatureScale s.position q<(W k)⁻¹ ∧
        (‖N (X q)-m‖<(W k)⁻¹^2 ∨ ‖N (X q)+m‖<(W k)⁻¹^2):=by
  intro X W
  obtain ⟨j,b,σ,p,jlim,bp,sg,bz,ratio,anchor,cap⟩:=D.at_one_ordinary_intermediate_scale_every_original_curvature_vanishes_and_all_material_normal_lines_converge_across_the_entire_signed_closed_halfspace flat
  have wp(k:ℕ):0<W k:=by dsimp [W];positivity
  have joint(k:ℕ):∀ᶠ i in atTop,∀q:s.carrier,(W k)⁻¹≤‖b i • X q‖→‖b i • X q‖≤W k→0≤σ*inner ℝ (X q) m→
      ‖X q‖*surfaceCurvatureScale s.position q<(W k)⁻¹ ∧
      (‖N (X q)-m‖<(W k)⁻¹^2 ∨ ‖N (X q)+m‖<(W k)⁻¹^2):=by
    let K:=closedBall (0:E3) (W k)∩{v:E3|(W k)⁻¹≤‖v‖ ∧ 0≤σ*inner ℝ v m}
    have ck:IsCompact K:=by
      have c1:IsClosed {v:E3|(W k)⁻¹≤‖v‖}:=isClosed_le continuous_const continuous_norm
      have ch:Continuous (fun v:E3=>σ*inner ℝ v m):=continuous_const.mul (continuous_id.inner (𝕜:=ℝ) continuous_const)
      have c2:IsClosed {v:E3|0≤σ*inner ℝ v m}:=isClosed_le continuous_const ch
      exact (isCompact_closedBall _ _).inter_right (c1.inter c2)
    have nk:(0:E3)∉K:=fun h=>(inv_pos.mpr (wp k)).not_ge (norm_zero (E:=E3) ▸ h.2.1)
    have epos:0<(W k)⁻¹^2:=sq_pos_of_pos (inv_pos.mpr (wp k))
    filter_upwards [cap normal K ck nk (fun z hz=>hz.2.2) _ epos] with i hi
    intro q lo up above
    have lev:0≤σ*inner ℝ (b i • X q) m:=by rw [real_inner_smul_left,←mul_assoc,mul_comm σ, mul_assoc];exact mul_nonneg (bp i).le above
    obtain ⟨curv,nor⟩:=hi q ⟨mem_closedBall_zero_iff.mpr up,lo,lev⟩
    rw [norm_smul,Real.norm_of_nonneg (bp i).le] at lo up
    have nonzero:0<‖X q‖:=by
      by_contra! h
      have z:=le_antisymm h (norm_nonneg _)
      rw [z,mul_zero] at lo
      exact (inv_pos.mpr (wp k)).not_ge lo
    refine ⟨?_,nor⟩
    calc ‖X q‖*surfaceCurvatureScale s.position q<‖X q‖*((W k)⁻¹^2*b i):=mul_lt_mul_of_pos_left curv nonzero
         _=(W k)⁻¹^2*(b i*‖X q‖):=by ring
         _≤(W k)⁻¹^2*W k:=mul_le_mul_of_nonneg_left up epos.le
         _=(W k)⁻¹:=by field_simp [(wp k).ne']
  have limit:Tendsto (fun k=>(W k)⁻¹) atTop (𝓝 0):=by
    change Tendsto (fun k:ℕ=>((k:ℝ)+1)⁻¹) atTop (𝓝 0)
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have select(k:ℕ):∃i:ℕ,k ≤ i ∧ b i<(W k)⁻¹^2 ∧ a (j i)/b i<(W k)⁻¹^2 ∧
      ∀q:s.carrier,(W k)⁻¹≤‖b i • X q‖→‖b i • X q‖≤W k→0≤σ*inner ℝ (X q) m→
      ‖X q‖*surfaceCurvatureScale s.position q<(W k)⁻¹ ∧
      (‖N (X q)-m‖<(W k)⁻¹^2 ∨ ‖N (X q)+m‖<(W k)⁻¹^2):=by
    have pos:0<(W k)⁻¹^2:=sq_pos_of_pos (inv_pos.mpr (wp k))
    exact ((eventually_ge_atTop k).and ((bz.eventually_lt_const pos).and ((ratio.eventually_lt_const pos).and (joint k)))).exists
  choose f fbig small sep rows using select
  have shrink(u:ℕ→ℝ)(pos:∀k,0≤u k)(ub:∀k,u k<(W k)⁻¹^2):Tendsto (fun k=>W k*u k) atTop (𝓝 0):=by
    apply squeeze_zero (fun k=>mul_nonneg (wp k).le (pos k)) _ limit
    intro k
    calc W k*u k≤W k*((W k)⁻¹^2):=mul_le_mul_of_nonneg_left (ub k).le (wp k).le
         _=(W k)⁻¹:=by field_simp [(wp k).ne']
  exact ⟨j ∘ f,b ∘ f,σ,p ∘ f,jlim.comp (tendsto_atTop_mono fbig tendsto_id),fun k=>bp _,sg,
    shrink _ (fun _=>(bp _).le) small,shrink _ (fun _=>(div_pos (D.marks.positive _) (bp _)).le) sep,fun k=>anchor _,rows⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_ordinary_sequence_has_expanding_half_annuli_of_uniformly_vanishing_original_radius_times_curvature_strictly_between_the_core_and_merger_scales
