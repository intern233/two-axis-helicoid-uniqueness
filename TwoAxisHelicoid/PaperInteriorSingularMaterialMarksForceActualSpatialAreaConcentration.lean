import TwoAxisHelicoid.PaperUniformRadialHitsGiveDivergentOriginalMarkedAreaInTranslatedSpatialBalls
import TwoAxisHelicoid.PaperTrueSingularPoleDisksContainEveryExactMaterialRayAlongInteriorFiberArcs
import TwoAxisHelicoid.PaperOriginalExactRadialContactsInGenuineLogarithmicCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace

/-- A genuine singularity supporting an interval of ideal marks concentrates physical area
at each interior mark whenever its fiber omits one direction. The spatial and material
neighborhoods are arbitrary, and the scale filter remains fixed. -/
theorem interior_points_of_a_proper_singular_ideal_fiber_force_true_angular_area_concentration
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop){z:E3}(nz:z≠0)
    (sing:∀U∈𝓝 z,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈U ∧ C<surfaceCurvatureScale (fun w=>a i • s.position w) q)
    (w p:RoundEndIdealCircle r):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let F:=materialLimitFiber l X (d ∘ j) z
    (p:ℂ)∉F → {v:RoundEndIdealCircle r|(v:ℂ)∈F}∈𝓝 w →
    ∀V∈𝓝 (w:ℂ),z∈areaConcentrationSet (s.rescaledAreaFrom {q:s.carrier|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ):=by
  let _:=S
  let _:=hS.1
  intro X F miss inner V nv B nB
  obtain ⟨b,bp,bsub⟩:=Metric.mem_nhds_iff.mp nB
  obtain ⟨V0,v0,ray⟩:=every_exact_material_ray_in_an_interior_ideal_arc_reaches_the_true_singular_point s j jp d core rp target rad a ap shr l fine nz sing w p miss inner
  obtain ⟨e,A,apA,ae,inv,win⟩:=genuine_logarithmic_collar_window rp rr hd target w.property nv
  obtain ⟨cθ,zeroθ⟩:=rotated_round_ideal_marks_vary_continuously w
  obtain ⟨σ,sp,ne⟩:=Metric.mem_nhds_iff.mp ((cθ.continuousAt (x:=0)).preimage_mem_nhds (by simpa only [zeroθ] using v0))
  let H:=min (A/2) (σ/2)
  have hp:0<H:=lt_min (half_pos apA) (half_pos sp)
  have angular(y:ℝ)(hy:y∈Icc (-H) H):(rotatedRoundIdealMark w y:ℂ)∈V0:=by
    apply ne;rw [mem_ball_zero_iff,Real.norm_eq_abs]
    exact (abs_le.mpr hy).trans_lt ((min_le_right ..).trans_lt (half_lt_self sp))
  let U:=((Ioo 0 A) ×ℂ (Icc (-H) H))
  have window(q:ℂ)(qu:q∈U):q∈e.target ∧ (w:ℂ)*Complex.exp q∈V ∧ (w:ℂ)*Complex.exp q∈d.target:=
    win q qu.1 ((abs_le.mpr qu.2).trans ((min_le_left ..).trans (half_le_self apA.le)))
  have hits(δ:ℝ)(dpos:0<δ):∀ᶠ i in (l:Filter ℕ),∀y∈Icc (-H) H,∃x∈Ioo (0:ℝ) δ,
        ‖a i • (e.symm ⟨x,y⟩:E3)-z‖≤b/4:=by
    have rt:r<r*Real.exp δ:=by simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr dpos) rp
    filter_upwards [ray _ rt (b/4) (by positivity)] with i choose
    intro y hy
    obtain ⟨q,atB,qs,low,upper,eq⟩:=choose (rotatedRoundIdealMark w y) (angular y hy)
    obtain ⟨x,hx,pr⟩:=actual_exact_radial_point_has_positive_log_depth rp w y low upper
    have value:e.symm (⟨x,y⟩:ℂ)=j q:=by rw [inv,pr,←eq,d.left_inv qs]
    refine ⟨x,hx,?_⟩
    rw [value,jp]
    exact (show dist (X i q) z<b/4 from atB).le
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have esc(i:ℕ):∃δ>0,∀x:ℝ,0<x→x<δ→∀y∈Icc (-H) H,b≤‖a i • (e.symm ⟨x,y⟩:E3)-z‖:=by
    let k:=(b+‖z‖)/(a i)
    obtain ⟨t,rt,far⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) k)
      (cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    have lim:Continuous (fun x:ℝ=>r*Real.exp x):=continuous_const.mul Real.continuous_exp
    obtain ⟨δ,dp,near⟩:=Metric.mem_nhds_iff.mp ((lim.continuousAt (x:=0)).preimage_mem_nhds
      (Iio_mem_nhds (show r*Real.exp 0<t by simpa using rt)))
    refine ⟨δ,dp,?_⟩
    intro x xp xt y _
    let ζ:ℂ:=⟨x,y⟩
    have law:‖(w:ℂ)*Complex.exp ζ‖=r*Real.exp x:=by rw [norm_mul,w.property,Complex.norm_exp]
    have lo:r<‖(w:ℂ)*Complex.exp ζ‖:=by rw [law];simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr xp) rp
    have hi:‖(w:ℂ)*Complex.exp ζ‖<t:=by
      rw [law];apply near;rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos xp];exact xt
    have large:k<‖(e.symm ζ:E3)‖:=by rw [inv];exact lt_of_not_ge (fun le=>far _ lo hi (mem_closedBall_zero_iff.mpr le))
    have hh: b+‖z‖<‖a i • (e.symm ζ:E3)‖:=by
      rw [norm_smul,Real.norm_of_nonneg (ap i).le,mul_comm];exact (div_lt_iff₀ (ap i)).mp large
    exact (by linarith [norm_sub_norm_le (a i • (e.symm ζ:E3)) z]:b≤‖a i • (e.symm ζ:E3)-z‖)
  have mass:=actual_translated_ball_has_divergent_marked_area_from_uniform_radial_penetration s hs j jp normal hS e ae apA
    (show -H<H by linarith) bp z a ap l (fun q h=>(window q h).1) esc hits
  apply ENNReal.tendsto_nhds_top
  intro n
  filter_upwards [(ENNReal.tendsto_nhds_top_iff_nat.mp mass) n] with i bound
  apply bound.trans_le
  apply mul_le_mul_of_nonneg_left (measure_mono _) bot_le
  rintro q ⟨⟨es,eq⟩,space⟩
  have qd:e.symm (e (j q))=d.symm ((w:ℂ)*Complex.exp (e (j q))):=inv _
  have id:j q=d.symm ((w:ℂ)*Complex.exp (e (j q))):=(e.left_inv es).symm.trans qd
  have ok:=window _ eq
  exact ⟨⟨id ▸ d.map_target ok.2.2,by rw [id,d.right_inv ok.2.2];exact ok.2.1⟩,bsub space⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.interior_points_of_a_proper_singular_ideal_fiber_force_true_angular_area_concentration
