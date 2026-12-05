import TwoAxisHelicoid.PaperTheOppositelyOrientedSecondRawSheetHasAnActualContinuousMaterialParametrizationOverTheWholePolarStrip
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- A full turn changes height by at most the slope bound times the
actual physical circumference. -/
theorem genuine_multigraph_height_changes_by_at_most_slope_times_circumference
    {M:Type*}[TopologicalSpace M]{X:M→Fin 3→ℝ}{κ:M→ℝ}{Ψ:ℂ→M}{u:ℂ→ℝ}
    {T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}{l L α σ:ℝ}{n:ℕ}
    (G:AlmostFlatMultigraph X κ T Ψ u l L α n σ)(nonneg:0≤σ)
    {r φ:ℝ}(rp:0<r)(r1:Real.log l<Real.log r)(r2:Real.log r<Real.log L)
    (angle:α<φ)(last:φ+2*Real.pi<α+2*Real.pi*(n:ℝ)) :
    let w:=fun θ:ℝ=>(Real.log r:ℂ)+(θ:ℂ)*I
    |u (w (φ+2*Real.pi))-u (w φ)|≤2*Real.pi*(σ*r):=by
  intro w
  let g:=u ∘ w
  have per:=Real.pi_pos
  have tg:φ<φ+2*Real.pi:=by linarith
  have inside{t:ℝ}(ht:t∈Icc φ (φ+2*Real.pi)):w t∈almostFlatLogRegion l L α n:=by
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [w,Complex.add_re,Complex.add_im,Complex.mul_I_im,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,zero_add]
    · exact r1
    · exact r2
    · exact angle.trans_le ht.1
    · exact ht.2.trans_lt last
  have dw(t:ℝ):HasDerivAt w I t:=by
    have hi:HasDerivAt ((↑):ℝ→ℂ) 1 t:=ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [one_mul] using (hi.mul_const I).const_add (Real.log r:ℂ)
  have derivative (t:ℝ)(ht:t∈Icc φ (φ+2*Real.pi)):
      HasDerivAt g (fderiv ℝ u (w t) I) t:=
    ((G.smooth _ (inside ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dw t)
  obtain ⟨t,ht,rate⟩:=exists_hasDerivAt_eq_slope g (fun v=>fderiv ℝ u (w v) I) tg (fun v hv=>(derivative v hv).continuousAt.continuousWithinAt)
    (fun v hv=>derivative v (Ioo_subset_Icc_self hv))
  have bound:=G.gradient _ (inside (Ioo_subset_Icc_self ht))
  have E:Real.exp (2*(w t).re)=r^2:=by
    change Real.exp (2*((Real.log r:ℂ)+(t:ℂ)*I).re)=_
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    rw [two_mul,Real.exp_add,Real.exp_log rp,pow_two]
  rw [E] at bound
  have absBound:|fderiv ℝ u (w t) I|≤σ*r:=by
    apply abs_le_of_sq_le_sq _ (mul_nonneg nonneg rp.le)
    nlinarith only [bound,sq_nonneg (fderiv ℝ u (w t) 1)]
  have delta:φ+2*Real.pi-φ=2*Real.pi:=by ring
  rw [rate,abs_div,delta,abs_of_pos (by positivity:0<2*Real.pi)] at absBound
  change |g (φ+2*Real.pi)-g φ|≤_
  exact ((div_le_iff₀ (by positivity:0<2*Real.pi)).mp absBound).trans_eq (mul_comm _ _)

/-- Both physical heights lie in the primary turn gap, with a separate
bound from the true curvature center. -/
theorem the_primary_and_interleaving_actual_heights_are_close_and_uniformly_near_the_true_curvature_center
    {s:PaperSurface}{ν:E3→E3}{a:ℝ}{q:s.carrier}{ℓ L σ:ℝ}{n:ℕ}
    (lp:0<ℓ)(outer:ℓ<L)(turns:1≤n)(sp:0≤σ)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)
    {r φ:ℝ}(inside:r∈Ioo ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L))(lower:ℓ≤r)
    (direction:φ∈Ioo (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2)) :
    let w:ℂ:=(Real.log r:ℂ)+(φ:ℂ)*I
    let h:=P.first.u w
    let j:=P.secondHeight (r,φ)
    |h-j|≤2*Real.pi*(σ*r) ∧ |h|≤3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+r) ∧ |j|≤3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+r) := by
  intro w h j
  let G:=P.first
  let x:=fun θ:ℝ=>(Real.log r:ℂ)+(θ:ℂ)*I
  have pp:=Real.pi_pos
  have n1:((n-1:ℕ):ℝ)+1=(n:ℝ):=by exact_mod_cast Nat.sub_add_cancel turns
  have lpos:=lp.trans outer
  have rp:=lp.trans_le lower
  have r1:=Real.log_lt_log (by positivity:0<ℓ/4) (show ℓ/4<r by linarith only [lp,lower])
  have r2:=Real.log_lt_log rp (show r<L by linarith only [inside.2,lpos])
  have θ1:G.α<φ:=by linarith only [pp,direction.1]
  have θ2:φ+2*Real.pi<G.α+2*Real.pi*(n:ℝ):=by nlinarith only [direction.2,pp,congrArg (fun k:ℝ=>2*Real.pi*k) n1]
  have region(θ:ℝ)(st:φ≤θ)(ed:θ≤φ+2*Real.pi): x θ∈almostFlatLogRegion (ℓ/4) L G.α n:=by
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [x,Complex.add_re,Complex.add_im,Complex.mul_I_im,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,zero_add]
    · exact r1
    · exact r2
    · exact θ1.trans_le st
    · exact ed.trans_lt θ2
  have control(θ:ℝ)(st:φ≤θ)(ed:θ≤φ+2*Real.pi):|G.u (x θ)|≤3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+r):=by
    have re:(x θ).re=Real.log r:=by simp [x]
    have radial:Real.log ℓ≤(x θ).re:=re ▸ Real.log_le_log lp lower
    have bound:=G.height_le_of_inner_anchor (fun v=>by rw [map_smul]) lp outer sp (region θ st ed) radial
    rwa [re,Real.exp_log rp] at bound
  have tpos:φ≤φ+2*Real.pi:=by linarith only [pp]
  have c₁:=control φ le_rfl tpos
  have c₂:=control _ tpos le_rfl
  obtain ⟨low,high⟩:=P.data.2.2.2.1 (r,φ) ⟨inside,direction⟩
  change G.u (x (φ+2*Real.pi))<j at low
  change j<h at high
  have diff:=genuine_multigraph_height_changes_by_at_most_slope_times_circumference G.graph sp rp r1 r2 θ1 θ2
  change |G.u (x (φ+2*Real.pi))-h|≤_ at diff
  refine ⟨?_,c₁,abs_le.mpr ⟨(abs_le.mp c₂).1.trans low.le,high.le.trans (abs_le.mp c₁).2⟩⟩
  rw [abs_of_pos (sub_pos.mpr high)]
  have ab:=abs_le.mp diff
  linarith only [low,ab.1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_primary_and_interleaving_actual_heights_are_close_and_uniformly_near_the_true_curvature_center

