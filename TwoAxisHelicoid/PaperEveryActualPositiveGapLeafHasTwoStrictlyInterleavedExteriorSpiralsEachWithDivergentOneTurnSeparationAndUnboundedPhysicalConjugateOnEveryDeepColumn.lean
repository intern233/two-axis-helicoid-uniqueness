import TwoAxisHelicoid.PaperTwoTrueExteriorSpiralsOfEveryActualPositivePrimaryGapLeafHaveDivergentRadialSeparationIntegralsOnEveryFixedAngularRayOfTheirWholeTwoSidedHorn
import TwoAxisHelicoid.PaperAnySpecifiedGlobalHarmonicDiskConjugateControlsTheExactFluxAndIntegrableCauchyRiemannErrorsOfEveryShallowTrueExteriorLogarithmicQuadrantOnItsLeaf
import TwoAxisHelicoid.PaperTwoInterleavedPhysicalSpiralsWhoseHornSeparationHasDivergentRadialIntegralHaveIndividuallyDivergentFullTurnHeightGapsStartingAtEveryRadius
import TwoAxisHelicoid.PaperLocalQuadrantSeparationIntegral
set_option maxHeartbeats 1500000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Interval
theorem every_actual_positive_primary_gap_leaf_has_two_strictly_interleaved_spirals_on_each_of_which_the_full_turn_height_gap_diverges_radially_and_every_global_physical_conjugate_is_unbounded_on_every_deep_column
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b)(T:ℝ){ε:ℝ}(ep:0<ε):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧ ∃Y Z:C(ℂ,E3),
    (∀z,Y z∈D.atlas.leaf x ∧ Z z∈D.atlas.leaf x) ∧
    (∀z:ℂ,0≤z.re → 0≤z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧ P (Z z)=P (Y z) ∧
      0<H (Y (z+k • I)) ∧ H (Y (z+k • I))<H (Z z) ∧ H (Z z)<H (Y z) ∧ H (Y z)<ε*R*Real.exp (z.re/2)) ∧
    (∀G∈({Y,Z}:Set C(ℂ,E3)),∀u θ:ℝ,0≤θ/k →
      Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,H (G ⟨u+s,θ⟩)-H (G ((⟨u+s,θ⟩:ℂ)+k • I))) atTop atTop) ∧
    ∀(V:ℂ→E3)(f:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)) →
     range (fun w:complexUnitDisk=>V (w:ℂ))=D.atlas.leaf x →
     (∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)) →
     AnalyticOnNhd ℂ f complexUnitDisk → (∀w∈complexUnitDisk,(f w).re=H (V w) ∧ (f w).im=φ (V w)) →
     ∀G∈({Y,Z}:Set C(ℂ,E3)),∀u>2,∀M:ℝ,∃z:ℂ,z.re=u ∧ 2<z.im/k ∧ M < |φ (G z)|:=by
  intro P H
  have act(q:E3):inner ℝ q n=H q:=real_inner_comm n q
  obtain ⟨B,bp,d,dp,K,kp,flux⟩:=a_prescribed_physical_harmonic_conjugate_on_the_global_disk_controls_every_true_shallow_quadrant_with_one_sheet_orientation_exact_flux_and_exponentially_integrable_errors D flat normal
  let δ:=min ε d
  have δp:0<δ:=lt_min ep dp
  obtain ⟨L,lp,R,large,k,ak,Y,Z,F,G,land,raw,_,_,horn,div⟩:=every_actual_positive_primary_gap_leaf_has_two_true_strictly_ordered_exterior_sheets_whose_radial_separation_integral_diverges_to_infinity_on_every_fixed_angular_ray D flat normal ws nz wh xr xp gap (max T B) δp
  have rp:0<R:=(le_max_right _ _).trans_lt large
  have br:B<R:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt large
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have ord(z:ℂ)(zx:0≤z.re)(zy:0≤z.im/k):P (Y z)=Complex.exp z*(R:ℂ) ∧ P (Z z)=P (Y z) ∧
      0<H (Y (z+k • I)) ∧ H (Y (z+k • I))<H (Z z) ∧ H (Z z)<H (Y z) ∧ H (Y z)<δ*R*Real.exp (z.re/2):=by
    obtain ⟨p,q,lo,a,b,c⟩:=raw z zx zy
    simp only [act] at lo a b c
    simpa only [Complex.real_smul] using And.intro p (And.intro (q.trans p.symm) (And.intro lo (And.intro a (And.intro b c))))
  have turn(A:C(ℂ,E3))(am:A∈({Y,Z}:Set C(ℂ,E3)))(u θ:ℝ)(q:0≤θ/k):
      Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,H (A ⟨u+s,θ⟩)-H (A ((⟨u+s,θ⟩:ℂ)+k • I))) atTop atTop:=by
    have trans:=genuine_radial_separation_and_both_one_turn_gaps_diverge_at_every_start_on_each_common_quadrant_ray (zero_lt_one.trans_le lp) rp kn (H ∘ Y) (H ∘ Z) (H ∘ F) (H ∘ G) (H.continuous.comp Y.continuous) (H.continuous.comp Z.continuous)
      (fun z a b=>⟨(ord z a b).2.2.2.1,(ord z a b).2.2.2.2.1⟩) (fun z hz hy=>by
        obtain ⟨_,_,_,_,_,_,_,eq⟩:=horn z hz
        exact ⟨congrArg H (eq hy).1,congrArg H (eq hy).2⟩) (by simpa only [act,Function.comp_apply] using div) u θ q
    apply trans.2 (H ∘ A)
    rcases Set.mem_insert_iff.mp am with rfl|e
    · simp
    · rw [Set.mem_singleton_iff.mp e];simp
  refine ⟨R,max_lt (((le_max_left _ _).trans (le_max_left _ _)).trans_lt large) rp,k,ak,Y,Z,land,?_,turn,?_⟩
  · intro z a b
    obtain ⟨p,q,r,s,t,l⟩:=ord z a b
    exact ⟨p,q,r,s,t,l.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le) (Real.exp_pos _).le)⟩
  intro V f φ emb ran geo an rep A am u hu M
  have one:=Set.mem_insert_iff.mp am
  have m(z:ℂ):A z∈D.atlas.leaf x:=by rcases one with rfl|e;exact (land _).1;exact Set.mem_singleton_iff.mp e ▸ (land _).2
  have form(z:ℂ)(a:0<z.re)(b:0<z.im/k):P (A z)=Complex.exp z*(R:ℂ) ∧ 0<H (A z) ∧ H (A z)<δ*R*Real.exp (z.re/2):=by
    obtain ⟨p,q,lo,s,t,l⟩:=ord z a.le b.le
    rcases one with rfl|e
    · exact ⟨p,(lo.trans s).trans t,l⟩
    · rw [Set.mem_singleton_iff.mp e];exact ⟨q.trans p,lo.trans s,t.trans l⟩
  obtain ⟨σ,sg,field⟩:=flux x xr (by simpa only [act] using gap _ ⟨xp,le_rfl⟩) V f φ emb ran geo an rep br δp (min_le_right _ _) kn A m form
  by_contra! col
  have θ:2<(3*k)/k:=by rw [mul_div_cancel_right₀ _ kn];norm_num
  let C:=(K*(δ*R))^3*Real.exp (3*(1/2))/R^2
  have cp:0≤C:=by dsimp [C];positivity
  obtain ⟨b,bound⟩:=local_quadrant_separation_integral_of_flux (H ∘ A) (φ ∘ A) kn sg hu θ cp (by norm_num : (0:ℝ)<1/2) col (by
    intro z a b
    obtain ⟨sm,sv,_,_,_,ex,ey⟩:=field z a b
    have ord':0<H (A (z+k • I)) ∧ H (A (z+k • I))<H (A z):=by
      obtain ⟨_,_,p,q,r,_⟩:=ord z a.le b.le
      have zre:0≤(z+k • I).re:=by simpa using a.le
      have zim:0≤(z+k • I).im/k:=by simp only [Complex.add_im,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one,add_div,div_self kn];linarith
      obtain ⟨_,_,p',q',r',_⟩:=ord (z+k • I) zre zim
      rcases one with rfl|e
      · exact ⟨p,q.trans r⟩
      · rw [Set.mem_singleton_iff.mp e];exact ⟨p'.trans q',r'.trans q⟩
    refine ⟨((H.analyticAt _).comp sm).contDiffAt,sv,ord'.1,ord'.2,?_,?_⟩
    all_goals simpa only [show -(1/2)*z.re= -z.re/2 by ring] using (by first | exact ex | exact ey))
  have ev:∀ᶠ r:ℝ in atTop,b < (∫s in (0:ℝ)..r,H (A ⟨u+s,3*k⟩)-H (A ((⟨u+s,3*k⟩:ℂ)+k • I))):=(turn A am u (3*k) (by linarith)) (eventually_gt_atTop b)
  obtain ⟨r,exceeds,pr⟩:=(ev.and (eventually_ge_atTop (0:ℝ))).exists
  exact (not_lt_of_ge (bound r pr)) exceeds
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_positive_primary_gap_leaf_has_two_strictly_interleaved_spirals_on_each_of_which_the_full_turn_height_gap_diverges_radially_and_every_global_physical_conjugate_is_unbounded_on_every_deep_column
