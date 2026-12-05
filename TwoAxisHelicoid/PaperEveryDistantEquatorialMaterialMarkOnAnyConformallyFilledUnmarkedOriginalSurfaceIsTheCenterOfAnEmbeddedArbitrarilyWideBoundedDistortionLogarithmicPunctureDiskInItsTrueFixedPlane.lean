import TwoAxisHelicoid.PaperACenteredPhysicalLogarithmicDiskFitsInsideAGenuineOrderedMultiturnRectangleAtItsPrescribedMaterialMarkAndUsesItsTrueComplexExponentialProjection
import TwoAxisHelicoid.PaperActualLogarithmicMaterialSheetsHaveConformalCollarCoordinatesOfUniformDistortion
import TwoAxisHelicoid.ComplexEndOnePointCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Complex Function
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- An arbitrary genuine equatorial mark is the center of an injective log
disk of any chosen radius in the actual conformal puncture. -/
theorem every_distant_mark_in_a_positive_equatorial_cone_of_one_conformally_filled_unmarked_original_surface_has_an_arbitrarily_wide_bounded_distortion_log_disk_about_it_in_the_true_fixed_spiral_plane
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){T:ChartedSpace ℂ M}(hc:IsComplexStructureOf M N T)
    (E:PuncturedComplexEnd M)(atlas:letI:=T;E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (D:ℝ)(dp:0<D):
    let P:=concentrationPlaneProjection mu
    ∃A>0,∃σ>0,∀p:M,A≤‖P p‖ → |inner ℝ m (p:E3)|≤σ*‖P p‖ →
      ∃f:ℂ→M,∃e:OpenPartialHomeomorph ℂ ℂ,e.source=ball 0 D ∧ (e:ℂ→ℂ)=E.coord ∘ f ∧
        f 0=p ∧ ContinuousOn f (ball 0 D) ∧ MapsTo f (ball 0 D) E.coord.source ∧
        (∀z∈ball (0:ℂ) D,P (f z:E3)=exp z*P p) ∧
        ∀z∈ball (0:ℂ) D,ContDiffAt ℝ ∞ e z ∧ ∀v:ℂ,‖fderiv ℝ e z v‖^2≤4*|(fderiv ℝ e z).det| *‖v‖^2:=by
  classical
  intro P
  let X:=coordinateToEuclidean ∘ s.position
  let ρ:=Real.exp D
  let B:=2*(D+1)+2
  have ρ₁:1≤ρ:=Real.one_le_exp dp.le
  have ρp:0<ρ:=Real.exp_pos _
  have turn:1≤B:=by dsimp [B];linarith
  obtain ⟨η,ep,go⟩:=every_distant_original_point_in_one_fixed_positive_equatorial_cone_can_be_placed_at_a_prescribed_radial_depth_and_inside_any_desired_full_phase_interval_of_an_actual_entire_ordered_spiral s (hs ▸ normal) mu fixed B turn
  let ε:=min η (1/2)
  have small:ε∈Ioc (0:ℝ) η:=⟨lt_min ep (by norm_num),min_le_left ..⟩
  obtain ⟨σ,sp,K,kp,provide⟩:=go ε small 1 one_pos ρ ρ₁ ρ ρ₁ le_rfl (D+1) ⟨by linarith,by dsimp only [B];linarith⟩
  obtain ⟨cap,bound⟩:=E.compact_core.exists_bound_of_continuousOn (P.continuous.comp (continuous_subtype_val:Continuous (Subtype.val:M→E3))).continuousOn
  let A:=max (K+1) (ρ*(cap+1))
  have Ap:0<A:=(show 0<K+1 by linarith).trans_le (le_max_left ..)
  refine ⟨A,Ap,σ,sp,?_⟩
  intro p far low
  let q:=j.symm p
  have actual:X q=(p:E3):=(jp _).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
  let R:=‖P p‖
  have Rp:0<R:=Ap.trans_le far
  have enough:K<R:=by linarith only [(le_max_left (K+1) (ρ*(cap+1))).trans far]
  let a:=ρ/R
  have seed:|inner ℝ (X q) m|≤σ*‖P (X q)‖:=by rw [actual];simpa only [real_inner_comm m (p:E3)] using low
  obtain ⟨ap,t₀,θ,F,base,emb,_,data,_⟩:=provide q seed (by change K<‖P (X q)‖;rwa [actual])
  let V:=ball (0:ℂ) D
  let domain:=Ici (1:ℝ) × Icc (0:ℝ) B
  obtain ⟨Z,zi,zeroR,zeroT,foot⟩:=an_actual_spiral_of_sufficient_angular_width_and_radial_depth_contains_a_centered_embedded_logarithmic_disk_with_exact_exponential_projection D dp t₀.val θ
  let f:=fun w:ℂ=>if hw:w∈V then j (F (Z ⟨w,hw⟩)) else p
  have fw(w:V):f w.val=j (F (Z w)):=dite_eq_left w.property
  have ctr:Z ⟨0,mem_ball_self dp⟩=(⟨ρ,ρ₁⟩,t₀):=Prod.ext (Subtype.ext zeroR) (Subtype.ext zeroT)
  have start:f 0=p:=by rw [fw ⟨0,mem_ball_self dp⟩,ctr,base];exact j.apply_symm_apply p
  have fc:ContinuousOn f V:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (j.continuous.comp (F.continuous.comp Z.continuous)).congr (fun w=>(fw w).symm)
  have fi:InjOn f V:=by
    intro z zv w wv eq
    rw [fw ⟨z,zv⟩,fw ⟨w,wv⟩] at eq
    exact congrArg Subtype.val (zi (emb.injective (j.injective eq)))
  have mark(w:domain):P (a • X (F w))=w.1.val • orientationRay (w.2.val:OrientationCircle) ∧
      (‖N (X (F w))-m‖<ε ∨ ‖N (X (F w))+m‖<ε):=by
    have tmp:=data w.1 w.2
    change P ((ρ/‖P (X q)‖) • X (F w))=_ ∧ _ at tmp
    rw [actual] at tmp
    exact ⟨tmp.1,tmp.2.2.2.2.2⟩
  have ap':0<a:=div_pos ρp Rp
  have fx(w:V):(f w:E3)=X (F (Z w)):=by rw [fw,jp];rfl
  have center:P (a • (p:E3))=ρ • orientationRay (t₀.val:OrientationCircle):=by
    have h:=(mark (⟨ρ,ρ₁⟩,t₀)).1
    rwa [base,actual] at h
  have proj(z:ℂ)(zv:z∈V):P (f z:E3)=exp z*P p:=by
    let w:V:=⟨z,zv⟩
    have eq:=((mark (Z w)).1).trans ((foot w).trans (congrArg (fun u:ℂ=>exp z*u) center.symm))
    rw [map_smul,map_smul,Complex.real_smul,Complex.real_smul,←mul_assoc,mul_comm (exp z) (a:ℂ),mul_assoc] at eq
    rw [fx w]
    exact mul_left_cancel₀ (by exact_mod_cast ap'.ne' : (a:ℂ)≠0) eq
  have inside:MapsTo f V E.coord.source:=by
    intro z zv
    let w:V:=⟨z,zv⟩
    have amp:=congrArg norm (mark (Z w)).1
    rw [map_smul,norm_smul,Real.norm_of_nonneg ap'.le,norm_smul,orientationRay_norm,mul_one,Real.norm_of_nonneg (zero_le_one.trans (Z w).1.property)] at amp
    by_contra no
    have b:=bound (f z) no
    change ‖P (f z)‖≤cap at b
    rw [fx w] at b
    have one:1≤a*‖P (X (F (Z w)))‖:=amp ▸ (Z w).1.property
    have inv:1≤a*cap:=one.trans (mul_le_mul_of_nonneg_left b ap'.le)
    have imposs:R≤ρ*cap:=by
      have fact:1≤ρ*cap/R:=by simpa only [a,div_mul_eq_mul_div] using inv
      simpa using (le_div_iff₀ Rp).mp fact
    have bad:ρ*(cap+1)≤R:=(le_max_right _ _).trans far
    nlinarith only [bad,imposs,ρp]
  have tilt(z:ℂ)(zv:z∈V):‖N (f z)-m‖≤1/2 ∨ ‖N (f z)+m‖≤1/2:=by
    rw [fx ⟨z,zv⟩]
    exact (mark (Z ⟨z,zv⟩)).2.imp (fun h=>h.le.trans (min_le_right ..)) (fun h=>h.le.trans (min_le_right ..))
  have iso(v:E3):‖fixedNormalProjection m v‖=‖P v‖:=(the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component mu v).1.symm
  obtain ⟨e,dom,ef,reg⟩:=an_original_logarithmic_material_sheet_defines_a_bounded_distortion_chart_in_the_true_collar s hs j jp normal hc E.coord atlas mu P iso isOpen_ball f fc fi inside (norm_pos_iff.mp Rp) proj tilt
  exact ⟨f,e,dom,ef,start,fc,inside,proj,reg⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_distant_mark_in_a_positive_equatorial_cone_of_one_conformally_filled_unmarked_original_surface_has_an_arbitrarily_wide_bounded_distortion_log_disk_about_it_in_the_true_fixed_spiral_plane
