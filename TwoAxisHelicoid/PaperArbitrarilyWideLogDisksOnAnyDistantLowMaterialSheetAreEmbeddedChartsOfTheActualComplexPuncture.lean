import TwoAxisHelicoid.PaperOneActualProjectedLogarithmicDiskOfArbitraryFixedRadiusStartsOnEachDistantEquatorialSheet
import TwoAxisHelicoid.PaperActualLogarithmicMaterialSheetsHaveConformalCollarCoordinatesOfUniformDistortion
import TwoAxisHelicoid.PaperEveryWideGenuineCenteredLogarithmicSheetGivesDistantPhysicalDisksInTheTrueCollar
import TwoAxisHelicoid.ComplexEndOnePointCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- From any far, sufficiently low material point, a prescribed disk in
log projection is one embedded actual puncture chart with distortion
bounded by four on the entire disk. -/
theorem every_wide_logarithmic_disk_from_a_distant_low_seed_embeds_in_the_genuine_complex_puncture_with_bounded_distortion
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){T:ChartedSpace ℂ M}(hc:IsComplexStructureOf M N T)
    (E:PuncturedComplexEnd M)(atlas:letI:=T;E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(line:∀t:ℝ,t • m∈s.image)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let x:=coordinateToEuclidean (s.position p)
      R≤‖x‖→κ≤‖‖x‖⁻¹ • x-inner ℝ (‖x‖⁻¹ • x) m • m‖→‖N x-m‖<ε ∨ ‖N x+m‖<ε)
    (D:ℝ)(dp:0<D):
    let P:=concentrationPlaneProjection mu
    ∃B>0,∃η>0,∀p:M,B≤‖P p‖→|inner ℝ m (p:E3)|≤η*‖P p‖→
      ∃f:ℂ→M,∃e:OpenPartialHomeomorph ℂ ℂ,e.source=ball 0 D ∧ (e:ℂ→ℂ)=E.coord ∘ f ∧
        f 0=p ∧ ContinuousOn f (ball 0 D) ∧ MapsTo f (ball 0 D) E.coord.source ∧
        (∀z∈ball (0:ℂ) D,P (f z:E3)=exp z*P p) ∧
        ∀z∈ball (0:ℂ) D,ContDiffAt ℝ ∞ e z ∧ ∀v:ℂ,‖fderiv ℝ e z v‖^2≤4*|(fderiv ℝ e z).det| *‖v‖^2:=by
  classical
  intro P
  let X:=coordinateToEuclidean ∘ s.position
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have mn:m≠0:=fun e=>by simp only [e,norm_zero,zero_ne_one] at mu
  have iso(v:E3):‖fixedNormalProjection m v‖=‖P v‖:=(the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component mu v).1.symm
  have ker(v:E3):P v=0↔v∈range (fun t:ℝ=>t • m):=by
    constructor
    · intro eq
      have vanish:fixedNormalProjection m v=0:=norm_eq_zero.mp ((iso v).trans (eq ▸ norm_zero))
      rw [fixedNormalProjection_apply,projectedTangentVelocity] at vanish
      exact ⟨_,(sub_eq_zero.mp vanish).symm⟩
    · rintro ⟨t,rfl⟩;rw [map_smul,(concentrationPlaneProjection_properties mu).2.1,smul_zero]
  obtain ⟨K,ck,inject⟩:=true_end_transverse_exponential_sections_over_arbitrary_connected_log_windows_are_injective s m mn line P P.continuous ker
  obtain ⟨k,bound⟩:=(ck.image (P.continuous.comp cx)).isBounded.subset_closedBall (0:ℂ)
  obtain ⟨c,_,near⟩:=large_original_projected_radii_with_comparable_height_are_in_the_true_collar_at_small_tilt s j jp E.coord E.compact_core N mu P iso tilt
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨a,ap,disks⟩:=every_large_low_actual_seed_carries_a_whole_fixed_radius_logarithmic_projection_disk s (N ∘ X) nc un orth mu tilt D dp
  let d:=Real.exp (-D)
  have dd:0<d:=Real.exp_pos _
  let B:=max a ((max c k+1)/d)
  refine ⟨B,ap.trans_le (le_max_left _ _),d/4,by positivity,?_⟩
  intro p far low
  let q:=j.symm p
  have xq:X q=(p:E3):=(jp _).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
  have big:max c k+1≤d*‖P p‖:=by rw [mul_comm];exact (div_le_iff₀ dd).mp ((le_max_right _ _).trans far)
  have p0:P p≠0:=norm_pos_iff.mp (ap.trans_le ((le_max_left _ _).trans far))
  obtain ⟨G,start,properties⟩:=disks q (by change a≤‖P (X q)‖;rw [xq];exact (le_max_left _ _).trans far) (by change |inner ℝ m (X q)|≤(d/4)*‖P (X q)‖;rwa [xq])
  let V:=closedBall (0:ℂ) D
  have proj(w:V):P (X (G w))=exp w.val*P p:=(properties w).1.trans (congrArg (fun x:E3=>exp w.val*P x) xq)
  have height(w:V):|inner ℝ m (X (G w))|≤d*‖P p‖:=by simpa only [xq] using (show |inner ℝ m (X (G w))|≤d*‖P (X q)‖ from (properties w).2)
  have sz(w:V):d*‖P p‖≤‖P (X (G w))‖:=by
    rw [proj,norm_mul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h:=neg_abs_le w.val.re
    have bd:= (Complex.abs_re_le_norm w.val).trans (mem_closedBall_zero_iff.mp w.property)
    linarith
  have free(w:V):G w∉K:=by
    intro wk
    have bad:=mem_closedBall_zero_iff.mp (bound (mem_image_of_mem (P ∘ X) wk))
    change ‖P (X (G w))‖≤k at bad
    linarith only [bad,sz w,big,le_max_right c k]
  have inj:Injective G:=(inject V ((convex_closedBall (0:ℂ) D).isPathConnected ⟨0,mem_closedBall_self dp.le⟩) G (P p) p0 free proj).1
  let U:=ball (0:ℂ) D
  let f:=fun w:ℂ=>if hw:w∈U then j (G ⟨w,ball_subset_closedBall hw⟩) else p
  have fw(w:ℂ)(hw:w∈U):f w=j (G ⟨w,ball_subset_closedBall hw⟩):=dite_eq_left hw
  let i:U→V:=fun w=>⟨w.val,ball_subset_closedBall w.property⟩
  have ci:Continuous i:=continuous_subtype_val.subtype_mk _
  have fc:ContinuousOn f U:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (j.continuous.comp (G.continuous.comp ci)).congr (fun w=>(fw w w.property).symm)
  have fi:InjOn f U:=by
    intro u hu v hv same
    rw [fw u hu,fw v hv] at same
    exact congrArg Subtype.val (inj (j.injective same))
  have fx(w:ℂ)(hw:w∈U):(f w:E3)=X (G ⟨w,ball_subset_closedBall hw⟩):=by rw [fw w hw,jp];rfl
  have fp(w:ℂ)(hw:w∈U):P (f w:E3)=exp w*P p:=(congrArg P (fx w hw)).trans (proj _)
  have tail(w:ℂ)(hw:w∈U):f w∈E.coord.source ∧ (‖N (f w)-m‖≤1/2 ∨ ‖N (f w)+m‖≤1/2):=by
    apply near
    · rw [fx w hw]
      exact (show c≤d*‖P p‖ by linarith only [big,le_max_left c k]).trans (sz _)
    · rw [fx w hw];exact (height _).trans (sz _)
  obtain ⟨e,dom,ef,regular⟩:=an_original_logarithmic_material_sheet_defines_a_bounded_distortion_chart_in_the_true_collar
    s hs j jp normal hc E.coord atlas mu P iso isOpen_ball f fc fi (fun w hw=>(tail w hw).1) p0 fp (fun w hw=>(tail w hw).2)
  refine ⟨f,e,dom,ef,?_,fc,fun w hw=>(tail w hw).1,fp,regular⟩
  rw [fw 0 (mem_ball_self dp),start];exact j.apply_symm_apply p
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_wide_logarithmic_disk_from_a_distant_low_seed_embeds_in_the_genuine_complex_puncture_with_bounded_distortion
