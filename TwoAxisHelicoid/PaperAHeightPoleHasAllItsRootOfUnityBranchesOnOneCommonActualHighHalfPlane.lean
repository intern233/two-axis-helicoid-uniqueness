import TwoAxisHelicoid.PaperEveryFinitePhysicalHeightPoleHasUniformInversePowerAndMeromorphicCoordinatesAtAllHighMaterialPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology
/-- Above one uniform physical height, the root-of-unity label is
continuous on the original surface. Each possible label has an actual
holomorphic inverse for the physical primitive on the whole half-plane. -/
theorem a_physical_pole_supplies_all_root_of_unity_sheets_and_a_continuous_distinguishing_label
    {M:Type*}[TopologicalSpace M](E:PuncturedComplexEnd M)(h:M→ℝ)(ch:Continuous h)
    (F:ℂ→ℂ)(mer:MeromorphicAt F 0){n:ℕ}(hn:0<n)
    (order:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ))
    (realpart:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=h (E.coord.symm z)):
    ∃(B:ℝ)(Q:M→ℂ),0<B ∧ ContinuousOn Q {p:M|B<h p} ∧ (∀p:M,B<h p→(Q p)^n=1) ∧
      ∀ζ:ℂ,ζ^n=1→∃J:ℂ→M,Tendsto J (cocompact ℂ) (cocompact M) ∧
        ∀w:ℂ,B<w.re→J w∈E.coord.source ∧ h (J w)=w.re ∧ Q (J w)=ζ ∧ F (E.coord (J w))=w ∧
          AnalyticAt ℂ (E.coord ∘ J) w ∧ deriv (E.coord ∘ J) w≠0:=by
  obtain ⟨f,k,b,δ,bp,dp,_,kn,small,large⟩:=finite_physical_height_pole_coordinates_hold_on_a_full_root_disk_and_all_high_original_points E h ch F mer hn order realpart
  let r:=physicalReciprocalRoot n
  have rn(w:ℂ):r w≠0:=physicalReciprocalRoot_ne_zero n w
  obtain ⟨K,compact,off⟩:=mem_cocompact.mp ((physicalReciprocalRoot_escapes_to_the_puncture hn).eventually (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) dp)))
  obtain ⟨d,bnd⟩:=(compact.image continuous_norm).bddAbove
  let B:=max b d
  have pos:0<B:=bp.trans_le (le_max_left _ _)
  have short(w:ℂ)(high:B<w.re):‖r w‖<δ:=by
    apply mem_ball_zero_iff.mp
    apply off
    intro wk
    exact ((le_max_right b d).trans_lt (high.trans_le (Complex.re_le_norm w))).not_ge (bnd (mem_image_of_mem _ wk))
  let Q:=fun p:M=>f (E.coord p)/r (F (E.coord p))
  have label(p:M)(hp:B<h p):=large p ((le_max_left _ _).trans_lt hp)
  refine ⟨B,Q,pos,?_,?_,?_⟩
  · intro p hp
    obtain ⟨ps,fa,ha,_,real⟩:=label p hp
    have cw:=E.coord.continuousAt ps
    have positive:0<(F (E.coord p)).re:=real ▸ pos.trans hp
    have hc:ContinuousAt (fun z:ℂ=>f z/r (F z)) (E.coord p):=
      fa.continuousAt.div ((physicalReciprocalRoot_analytic n positive).continuousAt.comp ha.continuousAt) (rn _)
    exact (hc.comp cw).continuousWithinAt
  · intro p hp
    obtain ⟨_,_,_,power,real⟩:=label p hp
    have non:F (E.coord p)≠0:=fun eq=>(pos.trans hp).ne' (real.symm.trans (congrArg Complex.re eq))
    change (f (E.coord p)/r (F (E.coord p)))^n=1
    have eq:(f (E.coord p))^n=(F (E.coord p))⁻¹:=by rw [power,inv_inv]
    rw [div_pow,physicalReciprocalRoot_pow hn non,eq,div_self (inv_ne_zero non)]
  · intro ζ zu
    have zn:ζ≠0:=by rintro rfl;simp [zero_pow hn.ne'] at zu
    have norm:‖ζ‖=1:=Complex.norm_eq_one_of_pow_eq_one zu hn.ne'
    let u:=fun w:ℂ=>ζ*r w
    let g:=k ∘ u
    let J:=E.coord.symm ∘ g
    have ulim:Tendsto u (cocompact ℂ) (𝓝[≠] (0:ℂ)):=by
      have rt:=physicalReciprocalRoot_escapes_to_the_puncture hn
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun w=>mul_ne_zero zn (rn w)⟩
      simpa only [mul_zero] using (tendsto_const_nhds (x:=ζ)).mul (tendsto_nhdsWithin_iff.mp rt).1
    have value(w:ℂ)(high:B<w.re):
        AnalyticAt ℂ g w ∧ g w∈E.coord.target ∧ f (g w)=u w ∧ F (g w)=w ∧ (F (g w)).re=h (J w):=by
      have positive:=pos.trans high
      have w0:w≠0:=fun eq=>positive.ne' (congrArg Complex.re eq)
      have un:u w≠0:=mul_ne_zero zn (rn w)
      have us:‖u w‖<δ:=by simpa only [u,norm_mul,norm,one_mul] using short w high
      obtain ⟨ka,gt,inv,eq,real⟩:=small (u w) (norm_pos_iff.mpr un) us
      refine ⟨ka.comp (analyticAt_const.mul (physicalReciprocalRoot_analytic n positive)),gt,inv,?_,real⟩
      change F (k (u w))=w
      rw [eq,show (u w)^n=w⁻¹ by rw [show u w=ζ*r w from rfl,mul_pow,zu,one_mul,physicalReciprocalRoot_pow hn w0],inv_inv]
    refine ⟨J,E.from_zero.comp (kn.comp ulim),?_⟩
    intro w high
    obtain ⟨ga,gt,fu,fw,real⟩:=value w high
    have eg:E.coord (J w)=g w:=E.coord.right_inv gt
    have actual:h (J w)=w.re:=real.symm.trans (congrArg Complex.re fw)
    have same:E.coord ∘ J=ᶠ[𝓝 w] g:=by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds high] with v hv
      exact E.coord.right_inv (value v hv).2.1
    have idNear:F ∘ g=ᶠ[𝓝 w] id:=by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds high] with v hv
      exact (value v hv).2.2.2.1
    have ha:AnalyticAt ℂ F (g w):=eg ▸ (label (J w) (actual ▸ high)).2.2.1
    have der:deriv F (g w)*deriv g w=1:=((ha.differentiableAt.hasDerivAt.comp w ga.differentiableAt.hasDerivAt).congr_of_eventuallyEq idNear.symm).unique (hasDerivAt_id w)
    refine ⟨E.coord.map_target gt,actual,?_,eg ▸ fw,ga.congr same.symm,?_⟩
    · change f (E.coord (J w))/r (F (E.coord (J w)))=ζ
      rw [eg,fu,fw]
      exact mul_div_cancel_right₀ ζ (rn w)
    · rw [same.deriv_eq]
      exact fun zero=>one_ne_zero (der.symm.trans (by rw [zero,mul_zero]))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_physical_pole_supplies_all_root_of_unity_sheets_and_a_continuous_distinguishing_label
