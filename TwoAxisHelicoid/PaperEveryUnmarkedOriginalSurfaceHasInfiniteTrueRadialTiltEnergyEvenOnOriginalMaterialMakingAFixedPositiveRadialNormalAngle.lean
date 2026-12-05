import TwoAxisHelicoid.PaperOneSequenceOfEveryUnmarkedSurfaceHasANonradialRegularPointInEachFurtherActualBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal

/-- On every arbitrary original surface some fixed positive angle band already
carries infinite regularized radial tilt energy. In particular the whole
original radial tilt energy is infinite for the specified geometric normal. -/
theorem every_original_surface_has_infinite_regularized_radial_tilt_energy_on_material_of_a_fixed_positive_radial_normal_angle
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun p:s.carrier=>regularizedPhysicalRadialTilt (X p) (N (X p))
    ∃δ:ℝ,0<δ ∧
      (s.physicalRiemannianArea.withDensity (fun p=>ENNReal.ofReal
        (if δ*‖X p‖≤ |inner ℝ (X p) (N (X p))| then W p else 0))) univ=⊤ ∧
      (s.physicalRiemannianArea.withDensity (fun p=>ENNReal.ofReal (W p))) univ=⊤:=by
  classical
  intro X W
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨a,ap,sh,all⟩:=every_unmarked_original_surface_has_one_scale_sequence_for_which_each_further_actual_blowdown_contains_a_nonradial_regular_point s normal
  obtain ⟨f,S,L,l,inc,_,_,_,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  obtain ⟨x,hx,nz,tilt⟩:=all f inc finer A blow reg hits outside
  let b:=a ∘ f
  have shrink:Tendsto b atTop (𝓝 0):=sh.comp inc.tendsto_atTop
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  let δ:= |inner ℝ x n|/(2*‖x‖)
  have xp:=norm_pos_iff.mpr nz
  have dp:0<δ:=div_pos (abs_pos.mpr tilt) (mul_pos (by norm_num) xp)
  have cut:δ*‖x‖< |inner ℝ x n|:=by
    have eq:δ*‖x‖= |inner ℝ x n|/2:=by dsimp only [δ];field_simp
    rw [eq];exact half_lt_self (abs_pos.mpr tilt)
  let F:=(l:Filter ℕ)
  have oriented(p:ℕ→s.carrier)(cv:Tendsto (fun i=>b i • X (p i)) F (𝓝 x)):
      ∀ᶠ i in F,δ*‖X (p i)‖≤ |inner ℝ (X (p i)) (N (X (p i)))|:=by
    obtain ⟨σ,sign,nn⟩:=regular_seq_unit_normal_tendsto nu orth A finer reg hits outside hx cv
    change Tendsto (fun i=>N (X (p i))) F (𝓝 (σ • n)) at nn
    have limit:Tendsto (fun i=>|inner ℝ (b i • X (p i)) (N (X (p i)))|) F (𝓝 |inner ℝ x n|):=by
      rcases sign with e|e
      · simpa only [e,one_smul] using (cv.inner (𝕜:=ℝ) nn).abs
      · simpa only [e,neg_one_smul,inner_neg_right,abs_neg] using (cv.inner (𝕜:=ℝ) nn).abs
    have compare:∀ᶠ i in F,δ*‖b i • X (p i)‖< |inner ℝ (b i • X (p i)) (N (X (p i)))|:=
      (tendsto_const_nhds.mul cv.norm).eventually_lt limit cut
    filter_upwards [compare] with i hi
    have bp:0<b i:=ap (f i)
    rw [norm_smul,Real.norm_of_nonneg bp.le,real_inner_smul_left,abs_mul,abs_of_pos bp,mul_left_comm] at hi
    exact ((mul_lt_mul_iff_right₀ bp).mp hi).le
  obtain ⟨r,rp,angle⟩:=uniform_physical_neighborhood_of_all_selected_points finer (fun i (p:s.carrier)=>b i • X p)
    (fun _ p=>δ*‖X p‖≤ |inner ℝ (X p) (N (X p))|) oriented
  obtain ⟨u,c,up,cp,positive⟩:=raw_nonzero_limit_tilt_gives_positive_original_radial_density finer shrink A hx nz reg hits outside _ nu orth tilt
  have mass(t:ℝ)(tp:0<t):=regular_original_rescalings_have_positive_ball_area finer A (x:=x) (reg x hx.2) (hits x hx.1) _ nc nu orth tp
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  refine ⟨δ,dp,?_,?_⟩
  · by_contra finite
    let Wδ(p:s.carrier):=if δ*‖X p‖≤ |inner ℝ (X p) (N (X p))| then W p else 0
    apply no_finite_energy_on_rescaled_positive_ball s.physicalRiemannianArea X cx.measurable Wδ A.positive (shrink.mono_left finer) nz (lt_min rp up) cp ?_ mass (lt_top_iff_ne_top.mpr finite)
    filter_upwards [angle,positive] with i choose density
    intro p hp
    have ok:=choose p (hp.trans_le (min_le_left _ _))
    change c*(b i)^2≤Wδ p
    rw [show Wδ p=W p from ite_eq_left ok]
    exact density p (hp.trans_le (min_le_right _ _))
  · by_contra finite
    exact tilt (regular_limit_tangent_contains_radius_of_finite_energy finer shrink A hx nz reg hits outside _ nc nu orth (lt_top_iff_ne_top.mpr finite))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_surface_has_infinite_regularized_radial_tilt_energy_on_material_of_a_fixed_positive_radial_normal_angle
