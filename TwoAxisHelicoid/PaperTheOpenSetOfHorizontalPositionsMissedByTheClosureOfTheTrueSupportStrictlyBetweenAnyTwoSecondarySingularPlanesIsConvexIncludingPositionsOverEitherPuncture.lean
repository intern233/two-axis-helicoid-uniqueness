import TwoAxisHelicoid.PaperEveryVerticalCutThroughASlabSupportPointHasAWholeHalfLineOfRealCoordinatesInsideEveryArbitrarilyThinVerticalStripIncludingCutsThroughEitherSingularPuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- A closed planar set is the complement of an open convex set when
every one of its dense marked points has an entire half-line of first
coordinates in arbitrarily thin strips in every orthonormal frame. -/
theorem thin_strips_with_whole_half_lines_of_projected_coordinates_force_the_complement_of_the_closure_to_be_convex
    (E:Set ℂ)(rays:∀x∈E,∀A:ℂ≃ₗᵢ[ℝ]ℂ,∀ε>0,
      let I:=(fun y:ℂ=>(A y).re) '' {y:ℂ|y∈E ∧ |(A y).im-(A x).im|<ε}
      Iic (A x).re⊆I ∨ Ici (A x).re⊆I):
    Convex ℝ (closure E)ᶜ := by
  apply convex_iff_add_mem.mpr
  intro u outsideU v outsideV a b ap bp total
  by_cases uv:u=v
  · subst v;simpa only [←add_smul,total,one_smul] using outsideU
  rcases ap.eq_or_lt with za|apos
  · have bz:b=1:=by linarith
    simpa only [←za,bz,zero_smul,one_smul,zero_add] using outsideV
  rcases bp.eq_or_lt with zb|bpos
  · have az:a=1:=by linarith
    simpa only [←zb,az,zero_smul,one_smul,add_zero] using outsideU
  let d:=v-u
  have dn:d≠0:=sub_ne_zero.mpr (Ne.symm uv)
  have dp:0<‖d‖:=norm_pos_iff.mpr dn
  let e:=‖d‖⁻¹ • d
  have unit:‖e‖=‖(1:ℂ)‖:=by dsimp only [e];rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr dp.le),inv_mul_cancel₀ dp.ne',norm_one]
  let A:ℂ≃ₗᵢ[ℝ]ℂ:=(ℝ ∙ (e-1))ᗮ.reflection
  have rot:A e=1:=Submodule.reflection_sub unit
  have de:‖d‖ • e=d:=by dsimp only [e];rw [smul_smul,mul_inv_cancel₀ dp.ne',one_smul]
  have step:A v-A u=(‖d‖:ℂ):=by
    rw [←map_sub]
    change A d=_
    conv_lhs => rw [←de,map_smul,rot]
    simp
  have real_step:(A v).re-(A u).re=‖d‖:=by simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re step
  have imag:(A v).im=(A u).im:=sub_eq_zero.mp (by simpa only [Complex.sub_im,Complex.ofReal_im] using congrArg Complex.im step)
  obtain ⟨ru,rup,uClear⟩:=Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds outsideU)
  obtain ⟨rv,rvp,vClear⟩:=Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds outsideV)
  let ε:=min ru rv / 3
  have ep:0<ε:=div_pos (lt_min rup rvp) (by norm_num)
  let z:=a • u+b • v
  have cr:Continuous (fun x:ℂ=>(A x).re):=Complex.continuous_re.comp A.continuous
  have ci:Continuous (fun x:ℂ=>(A x).im):=Complex.continuous_im.comp A.continuous
  have rz:(A z).re=a*(A u).re+b*(A v).re:=by simp only [z,map_add,map_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]
  have iz:(A z).im=(A u).im:=by
    simp only [z,map_add,map_smul,Complex.add_im,Complex.smul_im,smul_eq_mul,imag,←add_mul,total,one_mul]
  have above:(A u).re<(A z).re:=by
    rw [rz]
    have t:=congrArg (fun q:ℝ=>q*(A u).re) total
    have s:=congrArg (fun q:ℝ=>b*q) real_step
    nlinarith only [t,s,mul_pos bpos dp]
  have below:(A z).re<(A v).re:=by
    rw [rz]
    have t:=congrArg (fun q:ℝ=>q*(A v).re) total
    have s:=congrArg (fun q:ℝ=>a*q) real_step
    nlinarith only [t,s,mul_pos apos dp]
  intro closed
  have near:∀ᶠ w in 𝓝 z,(A u).re<(A w).re ∧ (A w).re<(A v).re ∧ |(A w).im-(A u).im|<ε:=by
    exact (cr.continuousAt.eventually_const_lt above).and ((cr.continuousAt.eventually_lt_const below).and (((ci.sub continuous_const).abs.continuousAt).eventually_lt_const (by change |(A z).im-(A u).im|<ε;rw [iz,sub_self,abs_zero];exact ep)))
  obtain ⟨w,we,wr,wl,wi⟩:=((mem_closure_iff_frequently.mp closed).and_eventually near).exists
  have bound(y v:ℂ)(eq:(A y).re=(A v).re):dist y v≤|(A y).im-(A v).im|:=by
    rw [←A.dist_map y v,dist_eq_norm]
    simpa only [Complex.sub_re,eq,sub_self,abs_zero,zero_add,Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (A y-A v)
  rcases rays w we A ε ep with left|right
  · obtain ⟨y,⟨ye,yi⟩,yr⟩:=left wr.le
    have size:=bound y u yr
    have sum:=abs_sub_le (A y).im (A w).im (A u).im
    have close:dist y u<ru:=by dsimp only [ε] at yi wi;linarith only [size,sum,yi,wi,min_le_left ru rv,rup]
    exact uClear (mem_ball.mpr close) (subset_closure ye)
  · obtain ⟨y,⟨ye,yi⟩,yr⟩:=right wl.le
    have size:=bound y v yr
    rw [imag] at size
    have sum:=abs_sub_le (A y).im (A w).im (A u).im
    have close:dist y v<rv:=by dsimp only [ε] at yi wi;linarith only [size,sum,yi,wi,min_le_right ru rv,rvp]
    exact vClear (mem_ball.mpr close) (subset_closure ye)

/-- The horizontal exterior of all *interior* slab material has a convex
open footprint. This includes the two horizontal puncture coordinates; the
boundary planes themselves are excluded from the projected support. -/
theorem the_complement_of_the_closed_horizontal_projection_of_the_true_support_strictly_between_any_two_secondary_singular_planes_is_convex
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/t i) q)
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀{lo hi:E3},lo∈S→hi∈S →
      Convex ℝ (closure (P '' {y:E3|y∈L ∧ H lo<H y ∧ H y<H hi}))ᶜ := by
  intro o Z L S H P here lo hi los his
  apply thin_strips_with_whole_half_lines_of_projected_coordinates_force_the_complement_of_the_closure_to_be_convex
  rintro _ ⟨x,⟨xl,low,high⟩,rfl⟩ A ε ep
  have rays:=in_every_arbitrarily_thin_vertical_strip_through_a_mark_between_two_singular_levels_the_slab_support_realizes_all_real_coordinates_of_one_entire_half_line D nz wh flat normal p tp tz here los his xl low high A ε ep
  let I:=(fun y:E3=>(A (P y)).re) '' {y:E3|y∈L ∧ H lo<H y ∧ H y<H hi ∧ |(A (P y)).im-(A (P x)).im|<ε}
  let J:=(fun v:ℂ=>(A v).re) '' {v:ℂ|v∈P '' {y:E3|y∈L ∧ H lo<H y ∧ H y<H hi} ∧ |(A v).im-(A (P x)).im|<ε}
  have sub:I⊆J:=by
    rintro _ ⟨y,⟨yl,lh,hh,im⟩,rfl⟩
    exact ⟨P y,⟨⟨y,⟨yl,lh,hh⟩,rfl⟩,im⟩,rfl⟩
  exact rays.imp (fun h=>h.trans sub) (fun h=>h.trans sub)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.thin_strips_with_whole_half_lines_of_projected_coordinates_force_the_complement_of_the_closure_to_be_convex
#print axioms TwoAxisHelicoid.Paper.the_complement_of_the_closed_horizontal_projection_of_the_true_support_strictly_between_any_two_secondary_singular_planes_is_convex
