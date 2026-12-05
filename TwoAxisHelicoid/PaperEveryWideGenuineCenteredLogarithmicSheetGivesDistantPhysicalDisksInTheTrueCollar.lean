import TwoAxisHelicoid.PaperEveryFarComparableMaterialPointIsInTheTrueCollarAndItsNormalHasSmallTilt
import TwoAxisHelicoid.PaperAllCenteredOriginalLogarithmicHalfStripsAgreeOnTheirEntireCommonPhysicalDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A disk in the log plane, centered far along a true transverse ray, lies
on one actual embedded material sheet of small tilt in the fixed collar.
Every point, including its exact unscaled physical projection, is retained. -/
theorem any_wide_true_logarithmic_strip_has_uniformly_distant_centered_material_disks_inside_the_collar
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ)(core:IsCompact d.sourceᶜ)(N:E3→E3){m u:E3}(mu:‖m‖=1)
    (P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀q:s.carrier,let y:=coordinateToEuclidean (s.position q)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε)
    {A D:ℝ}(dp:0<D)(wide:D≤A)
    (W:TrueCenteredAxialLogarithmicWindow s (N ∘ coordinateToEuclidean ∘ s.position) m u P A):
    ∃L:ℝ,∀x≥L,
      (∀z∈ball (0:ℂ) D,W.threshold≤((x:ℂ)+z).re ∧ |((x:ℂ)+z).im|≤A) ∧
      ∃f:ℂ→M,ContinuousOn f (ball 0 D) ∧ InjOn f (ball 0 D) ∧ MapsTo f (ball 0 D) d.source ∧
        (∀z∈ball (0:ℂ) D,P (f z:E3)=Complex.exp z*Complex.exp (x:ℂ)) ∧
        (∀z∈ball (0:ℂ) D,‖N (f z)-m‖≤1/2 ∨ ‖N (f z)+m‖≤1/2) ∧
        ∀z∈ball (0:ℂ) D,∀hz:W.threshold≤((x:ℂ)+z).re ∧ |((x:ℂ)+z).im|≤A,f z=j (W.graph ⟨(x:ℂ)+z,hz⟩):=by
  classical
  obtain ⟨B,bp,control⟩:=large_original_projected_radii_with_comparable_height_are_in_the_true_collar_at_small_tilt s j jp d core N mu P iso tilt
  obtain ⟨Q,sub⟩:=W.sublinear 1 zero_lt_one
  let R:=max B Q
  have rp:0<R:=bp.trans_le (le_max_left _ _)
  let L:=max W.threshold (Real.log R)+D
  refine ⟨L,?_⟩
  intro x hx
  let U:=ball (0:ℂ) D
  have realPart(z:ℂ)(hz:z∈U):max W.threshold (Real.log R)≤((x:ℂ)+z).re:=by
    have b:=mem_ball_zero_iff.mp hz
    have h:=Complex.abs_re_le_norm z
    rw [Complex.add_re,Complex.ofReal_re]
    linarith only [hx,b,h,neg_le_abs z.re,show L=max W.threshold (Real.log R)+D from rfl]
  have fit(z:ℂ)(hz:z∈U):W.threshold≤((x:ℂ)+z).re ∧ |((x:ℂ)+z).im|≤A:=by
    refine ⟨(le_max_left _ _).trans (realPart z hz),?_⟩
    simp only [Complex.add_im,Complex.ofReal_im,zero_add]
    exact (Complex.abs_im_le_norm z).trans ((mem_ball_zero_iff.mp hz).le.trans wide)
  let Z:U→{z:ℂ|W.threshold≤z.re ∧ |z.im|≤A}:=fun z=>⟨(x:ℂ)+(z:ℂ),fit z z.2⟩
  have zc:Continuous Z:=(continuous_const.add continuous_subtype_val).subtype_mk _
  let f:=fun z:ℂ=>if h:z∈U then j (W.graph (Z ⟨z,h⟩)) else j (W.graph (Z ⟨0,mem_ball_self dp⟩))
  have atZ(z:ℂ)(hz:z∈U):f z=j (W.graph (Z ⟨z,hz⟩)):=dite_eq_left hz
  have fc:ContinuousOn f U:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (j.continuous.comp (W.graph.continuous.comp zc)).congr (fun z=>(atZ z z.2).symm)
  have fi:InjOn f U:=by
    intro a ha b hb eq
    rw [atZ a ha,atZ b hb] at eq
    exact add_left_cancel (congrArg Subtype.val (W.injective (j.injective eq)))
  have p(z:ℂ)(hz:z∈U):P (f z:E3)=Complex.exp ((x:ℂ)+z):=by rw [atZ z hz,jp];exact W.projection _
  have ctrl(z:ℂ)(hz:z∈U):f z∈d.source ∧ (‖N (f z)-m‖≤1/2 ∨ ‖N (f z)+m‖≤1/2):=by
    have big:R≤Real.exp ((x:ℂ)+z).re:=(Real.log_le_iff_le_exp rp).mp ((le_max_right _ _).trans (realPart z hz))
    have sz:‖P (f z:E3)‖=Real.exp ((x:ℂ)+z).re:=by rw [p z hz,Complex.norm_exp]
    apply control (f z) (sz.symm ▸ (le_max_left B Q).trans big)
    rw [sz,atZ z hz,jp]
    simpa only [one_mul] using sub (Z ⟨z,hz⟩) ((le_max_right _ _).trans big)
  exact ⟨fit,f,fc,fi,fun z hz=>(ctrl z hz).1,fun z hz=>(p z hz).trans (by rw [Complex.exp_add,mul_comm]),
    fun z hz=>(ctrl z hz).2,fun z hz _=>atZ z hz⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_wide_true_logarithmic_strip_has_uniformly_distant_centered_material_disks_inside_the_collar
