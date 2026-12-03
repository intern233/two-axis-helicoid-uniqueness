import TwoAxisHelicoid.PaperRawLargeThirdAxisCylinderObstruction
import TwoAxisHelicoid.PaperAxesPlaneBlowdownCenterTangency
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology
noncomputable section

/-- A single scaling sequence of a genuine two-axis surface cannot
have all its spatial limit points in the plane of the two axes while
curvature remains locally bounded away from the origin. No area
growth, multiplicity, preassigned lamination, or regularity at the
origin is required. -/
theorem raw_blowdown_not_only_axes_plane_off_isolated_origin (s:PaperSurface)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (a:ℕ→ℝ) (positive:∀ n,0<a n) (shrinks:Tendsto a atTop (𝓝 0))
    (regular:∀ x:E3,x≠0 → ∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n • s.position w) q≤B) :
    ¬∀ y:E3,y 1≠0 → ∃ U∈𝓝 y,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∉U := by
  classical
  intro outside
  obtain ⟨R,Rp,obstruct⟩:=raw_large_cylinder_about_third_axis_has_boundary_or_vertical_tangent s horizontal vertical
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  let r:=fun n => max (R+1) (a n)⁻¹
  have far (n:ℕ) : R<r n := (by linarith : R<R+1).trans_le (le_max_left _ _)
  have rp (n:ℕ) := Rp.trans_lt (far n)
  let H:=fun n => r n/4
  choose q radius bad using fun n => obstruct (r n) (far n) (H n) (div_pos (rp n) (by norm_num)) normal
  choose p atp using fun n => (q n).property
  have position (n:ℕ) : coordinateToEuclidean (s.position (p n))=(q n:E3) := atp n
  let X:=fun n => a n • coordinateToEuclidean (s.position (p n))
  let P:= (spatialGraphProjection 0 2).comp surfaceCartesianEquiv.toContinuousLinearMap
  have invlarge : ∀ᶠ n in atTop, R+1≤(a n)⁻¹ := by
    have den : 0<R+1 := by linarith
    filter_upwards [shrinks.eventually (eventually_lt_nhds (inv_pos.mpr den))] with n less
    rw [le_inv_comm₀ den (positive n)]
    exact less.le
  have scale : ∀ᶠ n in atTop, a n*r n=1 := by
    filter_upwards [invlarge] with n hn
    rw [show r n=(a n)⁻¹ from max_eq_right hn,mul_inv_cancel₀ (positive n).ne']
  have radial : ∀ᶠ n in atTop,‖P (X n)‖=1 := by
    filter_upwards [scale] with n eq
    change ‖P (a n • coordinateToEuclidean (s.position (p n)))‖=1
    rw [position,map_smul,norm_smul,Real.norm_of_nonneg (positive n).le]
    exact (congrArg (fun u:ℝ => a n*u) (radius n)).trans eq
  have coordinate (n:ℕ) : X n 1=a n*(q n:E3) 1 := by
    change (a n • coordinateToEuclidean (s.position (p n))) 1=_
    rw [position];rfl
  have edgeOrBad : ∀ᶠ n in atTop, |X n 1|=1/4 ∨ (|X n 1|<1/4 ∧ N (q n) 1=0) := by
    filter_upwards [scale] with n eq
    rw [coordinate,abs_mul,abs_of_pos (positive n)]
    have normalized : a n*H n=1/4 := by dsimp [H];rw [←mul_div_assoc,eq]
    rcases bad n with e|⟨e,zero⟩
    · exact Or.inl ((congrArg (fun t:ℝ => a n*t) e).trans normalized)
    · exact Or.inr ⟨(mul_lt_mul_of_pos_left e (positive n)).trans_eq normalized,zero⟩
  let box:=Icc (fun _:Fin 3 => (-1:ℝ)) (fun _:Fin 3 => (1:ℝ))
  have compact : IsCompact (coordinateToEuclidean '' box) := isCompact_Icc.image coordinateToEuclidean.continuous
  have inBox : ∀ᶠ n in atTop, X n∈coordinateToEuclidean '' box := by
    filter_upwards [radial,edgeOrBad] with n norm branch
    have hr : |(P (X n)).re|≤1 := (Complex.abs_re_le_norm _).trans_eq norm
    have hi : |(P (X n)).im|≤1 := (Complex.abs_im_le_norm _).trans_eq norm
    have hm : |X n 1|≤1 := by
      rcases branch with e|e
      · linarith
      · linarith [e.1]
    have all (i:Fin 3) : |X n i|≤1 := by fin_cases i <;> assumption
    exact ⟨WithLp.ofLp (X n),⟨fun i => (abs_le.mp (all i)).1,fun i => (abs_le.mp (all i)).2⟩,rfl⟩
  obtain ⟨x,_,φ,mono,lim⟩:=compact.tendsto_subseq' inBox.frequently
  have φlim:=mono.tendsto_atTop
  have mid : x 1=0 := by
    by_contra off
    obtain ⟨U,ux,emptyU⟩:=outside x off
    obtain ⟨n,inside,miss⟩:=((lim.eventually ux).and (φlim.eventually emptyU)).exists
    exact miss (p (φ n)) inside
  have radlim : Tendsto (fun n => ‖P (X (φ n))‖) atTop (𝓝 ‖P x‖) := P.continuous.norm.continuousAt.tendsto.comp lim
  have radialX : ‖P x‖=1 := tendsto_nhds_unique radlim
    (tendsto_const_nhds.congr' ((φlim.eventually radial).mono fun n h => h.symm))
  have nonzero : x≠0 := by intro z;rw [z,map_zero,norm_zero] at radialX;norm_num at radialX
  have midlim : Tendsto (fun n => |X (φ n) 1|) atTop (𝓝 0) := by
    have cont : Continuous (fun y:E3 => |y 1|) := ((continuous_apply 1).comp surfaceCartesianEquiv.continuous).abs
    simpa only [mid,abs_zero,Function.comp_def] using cont.continuousAt.tendsto.comp lim
  have allBad : ∀ᶠ n in atTop,N (coordinateToEuclidean (s.position (p (φ n)))) 1=0 := by
    filter_upwards [φlim.eventually edgeOrBad,midlim.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n branches sm
    rw [position]
    exact (branches.resolve_left sm.ne).2
  obtain ⟨U,ux,B,bound⟩:=regular x nonzero
  apply regular_axes_plane_blowdown_center_not_always_vertical s normal (a ∘ φ) (fun n => positive _)
    (p ∘ φ) lim ⟨U,ux,B,φlim.eventually bound⟩ (fun y off => ?_) allBad
  obtain ⟨V,vx,vacant⟩:=outside y off
  exact ⟨V,vx,φlim.eventually vacant⟩
end
end TwoAxisHelicoid.Paper
