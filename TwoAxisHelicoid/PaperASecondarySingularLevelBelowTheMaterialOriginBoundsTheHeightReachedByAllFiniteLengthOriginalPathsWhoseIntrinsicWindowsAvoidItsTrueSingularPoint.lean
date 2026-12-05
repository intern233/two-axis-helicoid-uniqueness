import TwoAxisHelicoid.PaperAllOriginalPathsCrossingBothSidesOfAnySingularHeightInsideAFixedCompactWindowAvoidingItsUniqueSecondarySingularityHaveUnboundedTrueRescaledLength
import TwoAxisHelicoid.PaperTheGenuineAxialHalfTurnSwapsMaterialSidesPreservesCurvatureAndShortPaths
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff Manifold

/-- If each bounded intrinsic window avoids a genuine singular point
below the normalized center then the whole window is trapped above
its singular height, with arbitrary positive error. -/
theorem a_secondary_singular_level_below_the_material_origin_bounds_from_below_every_finite_true_intrinsic_window_that_stays_away_from_its_singular_point
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){c:ℕ→ℝ}(grow:Tendsto c (D.l:Filter ℕ) atTop):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→
    ∀x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ),inner ℝ x n<0→
    (∀M>0,∃r>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,dist (Z i u) x<r→¬HasShortPhysicalPath (X i) (p i) u (M/c i))→
    ∀M>0,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (M/c i)→
      inner ℝ x n-ε< inner ℝ (Z i q) n := by
  intro X o Z ow x hit negative avoids M mp ε ep
  obtain ⟨r,rp,avoid⟩:=avoids M mp
  let K:=closedBall (0:E3) M \ ball x r
  have compact:IsCompact K:=(isCompact_closedBall 0 M).diff isOpen_ball
  have out:x∉K:=fun hx=>hx.2 (mem_ball_self rp)
  let t:=fun i=>if 0<c i then (c i)⁻¹ else 1
  have tp(i:ℕ):0<t i:=by dsimp only [t];split <;> positivity
  have same:t=ᶠ[(D.l:Filter ℕ)] (fun i=>(c i)⁻¹):=(grow.eventually_gt_atTop 0).mono fun i ci=>by dsimp only [t];rw [ite_eq_left ci]
  have tz:Tendsto t (D.l:Filter ℕ) (𝓝 0):=(tendsto_inv_atTop_zero.comp grow).congr' same.symm
  have xs:x∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ):=by
    intro u up H
    filter_upwards [hit u up H,same] with i ⟨v,hv,cv⟩ eq
    exact ⟨v,eq.symm ▸ hv,eq.symm ▸ cv⟩
  let e:=min ε (-(inner ℝ x n)/2)
  have epos:0<e:=lt_min ep (by linarith only [negative])
  let B:ℝ≥0:=⟨M,mp.le⟩
  have crossed:=actual_rectifiable_paths_crossing_both_sides_of_a_secondary_singular_height_in_a_compact_window_avoiding_that_unique_singularity_have_unbounded_length D nz wh flat normal p tp tz ow x xs K compact out B e epos
  filter_upwards [crossed,avoid,same,grow.eventually_gt_atTop 0] with i forbid free eq ci q path
  by_contra! below
  let Y:=coordinateToEuclidean ∘ centeredCurvatureDilation s.position (p i) (a i/t i)
  have ident(v:s.carrier):Y v=Z i v:=by
    dsimp only [Y,comp_apply,centeredCurvatureDilation,Z,o,X]
    rw [map_smul,map_sub,←smul_sub,smul_smul,eq,div_inv_eq_mul,mul_comm]
  have space(u v:s.carrier):dist (Y u) (Y v)=c i*dist (X i u) (X i v):=by rw [ident,ident];dsimp only [Z];rw [dist_smul₀,Real.norm_of_nonneg ci.le,dist_sub_right]
  have orig:Y (p i)=0:=by rw [ident];simp only [Z,o,sub_self,smul_zero]
  obtain ⟨γ,k,size,lip⟩:=path
  have short(t:unitInterval):HasShortPhysicalPath (X i) (p i) (γ t) (M/c i):=short_original_physical_path_has_a_short_prefix γ k size lip t
  have imageK(v:unitInterval):Y (γ v)∈K:=by
    refine ⟨?_,?_⟩
    · rw [mem_closedBall_zero_iff,←dist_zero_right,←orig,space]
      exact (mul_comm (c i) _ ▸ (le_div_iff₀ ci).mp (short v).dist_le)
    · intro near
      rw [mem_ball,ident] at near
      exact free (γ v) near (short v)
  have lips:LipschitzWith B (Y ∘ γ):=LipschitzWith.of_dist_le_mul (fun u v=>by
    rw [comp_apply,comp_apply,space]
    have old:=mul_le_mul_of_nonneg_left (lip.dist_le_mul u v) ci.le
    have budget:c i*(k:ℝ)≤M:=by rw [mul_comm];exact (le_div_iff₀ ci).mp size
    exact old.trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right budget dist_nonneg))
  have up:∃u,inner ℝ n x+e≤ inner ℝ n (Y (γ u)):=by
    refine ⟨0,?_⟩
    rw [γ.source,orig,inner_zero_right,real_inner_comm x n]
    have ee:=min_le_right ε (-(inner ℝ x n)/2)
    change inner ℝ x n+e≤0
    linarith only [ee,negative]
  have down:∃u,inner ℝ n (Y (γ u))≤ inner ℝ n x-e:=by
    refine ⟨1,?_⟩
    rw [γ.target,ident,real_inner_comm (Z i q) n,real_inner_comm x n]
    have ee:e≤ε:=min_le_left _ _
    linarith only [ee,below]
  have tooBig:=forbid γ.toContinuousMap imageK down up
  have le:eVariationOn (Y ∘ γ) univ≤(B:ℝ≥0∞):=by
    let j:unitInterval→ℝ:=Subtype.val
    have mono:Monotone j:=fun _ _ h=>h
    have ud:Icc (0:unitInterval) 1=univ:=eq_univ_of_forall fun z=>⟨z.2.1,z.2.2⟩
    have variation:eVariationOn (id:unitInterval→unitInterval) univ=1:=by
      change eVariationOn j univ=1
      have g:=(mono.monotoneOn univ).eVariationOn_eq (a:=(0:unitInterval)) (b:=1) (mem_univ _) (mem_univ _)
      simpa only [ud,inter_self,show j 1=1 from rfl,show j 0=0 from rfl,sub_zero,ENNReal.ofReal_one] using g
    simpa only [comp_id,variation,mul_one] using lips.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (s:=(univ:Set unitInterval)))
  exact tooBig.not_ge le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_secondary_singular_level_below_the_material_origin_bounds_from_below_every_finite_true_intrinsic_window_that_stays_away_from_its_singular_point
