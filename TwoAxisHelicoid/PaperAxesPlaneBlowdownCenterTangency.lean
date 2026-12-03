import TwoAxisHelicoid.PaperCenteredBlowdownNormalTilt
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- At a regular limiting center, confinement of every spatial limit
point to the plane of the two given axes rules out a sequence of
tangent planes containing the perpendicular direction. The sequence
is recentered after extraction, with no transfer of an old atlas. -/
theorem regular_axes_plane_blowdown_center_not_always_vertical (s:PaperSurface)
    {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    (a:ℕ→ℝ) (positive:∀ n,0<a n) (p:ℕ→s.carrier) {x:E3}
    (conv:Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) atTop (𝓝 x))
    (regular:∃ V∈𝓝 x, ∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n • s.position w) q≤B)
    (outside:∀ y:E3,y 1≠0 → ∃ U∈𝓝 y,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∉U) :
    ¬∀ᶠ n in atTop,N (coordinateToEuclidean (s.position (p n))) 1=0 := by
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have finer : (l:Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨V,vnear,B,bound⟩:=regular
  obtain ⟨ψ,P,center,_,an,_,jets,diff,_,limits⟩:=paper_regular_centered_limit_patch_along s l finer
    a positive p conv vnear B bound (L:={y:E3|y 1=0}) outside
  have z0 : (0:ℂ)∈ball 0 (1/4096) := mem_ball_self (by norm_num)
  let D:=fderiv ℝ P 0
  let ρ:=spatialGraphProjection 0 2
  have lin : HasFDerivAt P D 0 := (an _ z0).differentiableAt.hasFDerivAt
  have mid (v:ℂ) : D v 1=0 := by
    have zeros : (fun z => P z 1)=ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds z0] with z hz
      exact (jets z hz).2.2
    have deriv:=((ContinuousLinearMap.proj (1:Fin 3) : (Fin 3→ℝ) →L[ℝ] ℝ).hasFDerivAt.comp 0 lin).fderiv
    have zero := zeros.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_const_apply] at zero
    have equality : (ContinuousLinearMap.proj (1:Fin 3) : (Fin 3→ℝ) →L[ℝ] ℝ).comp D=0 := deriv.symm.trans zero
    exact congrArg (fun L:ℂ →L[ℝ] ℝ => L v) equality
  have one : Injective (ρ.comp D) := by
    intro u v h
    apply (jets 0 z0).2.1
    funext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact (mid u).trans (mid v).symm
    · exact congrArg Complex.im h
  have onto : Surjective (ρ.comp D):=LinearMap.injective_iff_surjective.mp one
  obtain ⟨u,eu⟩:=onto 1
  obtain ⟨v,ev⟩:=onto I
  have du : D u=![1,0,0] := by
    funext i;fin_cases i
    · exact congrArg Complex.re eu
    · exact mid u
    · exact congrArg Complex.im eu
  have dv : D v=![0,0,1] := by
    funext i;fin_cases i
    · exact congrArg Complex.re ev
    · exact mid v
    · exact congrArg Complex.im ev
  let Y (n:ℕ):=fun z => a n • s.position (ψ n z)
  let d (n:ℕ):=fderiv ℝ (Y n) 0
  let W (v:ℂ) (n:ℕ):=coordinateToEuclidean (d n v)
  let normField (n:ℕ):=N (coordinateToEuclidean (s.position (p n)))
  have unit (n:ℕ) : ‖normField n‖=1:=normal.unit _ ⟨p n,rfl⟩
  have lim (w:ℂ) : Tendsto (W w) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (D w))) := by
    have val : Continuous (fun t:ℂ →L[ℝ] (Fin 3→ℝ) => t w):=continuous_id.clm_apply continuous_const
    exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (val.continuousAt.tendsto.comp (limits.tendsto_at z0))
  have ort (w:ℂ) : ∀ᶠ n in (l:Filter ℕ),⟪W w n,normField n⟫_ℝ=0 := by
    filter_upwards [finer center] with n eq
    let X:=fun z => coordinateToEuclidean (s.position (ψ n z))
    have der : HasFDerivAt X ((a n)⁻¹ • coordinateToEuclidean.comp (d n)) 0 := by
      have hz:=(coordinateToEuclidean.hasFDerivAt.comp 0 (diff n 0 z0).hasFDerivAt).const_smul (a n)⁻¹
      change HasFDerivAt (fun z => (a n)⁻¹ • coordinateToEuclidean (a n • s.position (ψ n z))) _ 0 at hz
      simpa only [map_smul,smul_smul,inv_mul_cancel₀ (positive n).ne',one_smul] using hz
    have o:=normal.perpendicular X 0 _ der (.of_forall fun z => ⟨ψ n z,rfl⟩) w
    change ⟪(a n)⁻¹ • W w n,N (coordinateToEuclidean (s.position (ψ n 0)))⟫_ℝ=0 at o
    rw [eq,real_inner_smul_left] at o
    exact (mul_eq_zero.mp o).resolve_left (inv_ne_zero (positive n).ne')
  have dot (w:ℂ) : Tendsto (fun n => ⟪coordinateToEuclidean (D w),normField n⟫_ℝ) (l:Filter ℕ) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [Metric.tendsto_nhds.mp (lim w) ε ep,ort w] with n small perp
    have b:=abs_real_inner_le_norm (coordinateToEuclidean (D w)-W w n) (normField n)
    rw [inner_sub_left,perp,sub_zero,unit,mul_one] at b
    rw [Real.dist_eq,sub_zero]
    exact b.trans_lt (by rw [←dist_eq_norm,dist_comm];exact small)
  have first : Tendsto (fun n => normField n 0) (l:Filter ℕ) (𝓝 0) := by
    simpa [du,PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,coordinateToEuclidean] using dot u
  have third : Tendsto (fun n => normField n 2) (l:Filter ℕ) (𝓝 0) := by
    simpa [dv,PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,coordinateToEuclidean] using dot v
  intro vanishes
  obtain ⟨n,⟨oneSmall,threeSmall⟩,zero⟩:=(((first.eventually (Metric.ball_mem_nhds _ (by norm_num : 0<(1/4:ℝ)))).and
    (third.eventually (Metric.ball_mem_nhds _ (by norm_num : 0<(1/4:ℝ))))).and (finer vanishes)).exists
  have sq:=unit_normal_coordinate_sq (unit n)
  change normField n 1=0 at zero
  rw [zero] at sq
  change dist (normField n 0) 0 < 1/4 at oneSmall
  change dist (normField n 2) 0 < 1/4 at threeSmall
  rw [Real.dist_eq,sub_zero,abs_lt] at oneSmall threeSmall
  nlinarith [oneSmall.1,oneSmall.2,threeSmall.1,threeSmall.2,
    mul_pos (sub_pos.mpr oneSmall.2) (sub_pos.mpr oneSmall.1),
    mul_pos (sub_pos.mpr threeSmall.2) (sub_pos.mpr threeSmall.1)]
end
end TwoAxisHelicoid.Paper
