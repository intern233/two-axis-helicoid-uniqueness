import TwoAxisHelicoid.PaperPrescribedReflectedEndpointsAreSeparated
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology
open scoped Topology
/-- A continuous signed division of the genuine ideal circle. Every pair
of points with opposite signs has actual disjoint material windows after
removing the same physical line in a sufficiently deep collar. -/
theorem material_line_with_swapped_transverse_ends_has_two_signed_open_arcs
    {M:Type*}[TopologicalSpace M](d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(γ:ℝ→M)(cg:Continuous γ)
    (sl:∀ᶠ t in atBot,γ t∈d.source)(sr:∀ᶠ t in atTop,γ t∈d.source)
    (p q:RoundEndIdealCircle r)(pq:p≠q)(lp:Tendsto (d ∘ γ) atBot (𝓝 (p:ℂ)))
    (lq:Tendsto (d ∘ γ) atTop (𝓝 (q:ℂ)))(B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)
    (inv:Involutive B)(bp:B p=p)(bq:B q=q)(u v:RoundEndIdealCircle r)(uv:u≠v)(bu:B u=v):
    ∃g:RoundEndIdealCircle r→ℝ,Continuous g ∧ 0<g u ∧ g v<0 ∧
    (∀w,g w=0 ↔ w=p ∨ w=q) ∧
    ∀x y,0<g x→g y<0→RoundEndSpecifiedWindows d r (range γ) x y:=by
  let f:=roundBoundaryTwoPointCoordinate (p:ℂ) (q:ℂ)
  let g:=fun z:RoundEndIdealCircle r=>(f z).im
  have diff:(p:ℂ)≠(q:ℂ):=fun e=>pq (Subtype.ext e)
  have qn:(q:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq q.property.symm)
  have nr:‖(p:ℂ)‖=‖(q:ℂ)‖:=p.property.trans q.property.symm
  have atC(z:RoundEndIdealCircle r):ContinuousAt f (z:ℂ):=round_boundary_two_point_continuousAt qn diff nr (q.property.trans z.property.symm).le
  have ct:Continuous g:=continuous_iff_continuousAt.mpr (fun z=>continuous_im.continuousAt.comp
    ((atC z).comp (f:=fun b:RoundEndIdealCircle r=>(b:ℂ)) (x:=z) continuous_subtype_val.continuousAt))
  obtain ⟨pp,qq⟩:=round_boundary_two_point_endpoints qn diff
  have gr(z:RoundEndIdealCircle r):g z=0 ↔ z=p ∨ z=q:=by
    constructor
    · intro zero
      have unit:‖f z‖=1:=round_boundary_two_point_on_circle qn diff nr (q.property.trans z.property.symm)
      have sq:(f z).re^2+(f z).im^2=1:=by
        have h:=congrArg (fun a:ℝ=>a^2) unit
        change ‖f z‖^2=(1:ℝ)^2 at h
        rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at h
        simpa only [pow_two] using h
      have zi:(f z).im=0:=zero
      rw [zi] at sq
      have ei:(f z).re= -1 ∨ (f z).re=1:=by
        have fact:((f z).re+1)*((f z).re-1)=0:=by nlinarith
        rcases mul_eq_zero.mp fact with a|a <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
      have inject:=round_boundary_two_point_injective qn diff nr
      have zS:‖(q:ℂ)‖≤‖(z:ℂ)‖:=(q.property.trans z.property.symm).le
      rcases ei with a|a
      · left;apply Subtype.ext;apply inject zS nr.ge
        change f z=f p;rw [show f p= -1 from pp];exact Complex.ext (by simpa using a) (by simpa using zi)
      · right;apply Subtype.ext;apply inject zS (show ‖(q:ℂ)‖≤‖(q:ℂ)‖ from le_rfl)
        change f z=f q;rw [show f q=1 from qq];exact Complex.ext (by simpa using a) (by simpa using zi)
    · rintro (e|e)
      · rw [e];change (f p).im=0;rw [show f p= -1 from pp];simp
      · rw [e];change (f q).im=0;rw [show f q=1 from qq];simp
  have uq:u≠q:=by rintro rfl;exact uv (bq.symm.trans bu)
  have vq:v≠q:=fun eq=>uq (B.injective (bu.trans (eq.trans bq.symm)))
  have us:=round_boundary_real_gives_disk_imaginary_sign qn diff nr (u.property.trans q.property.symm) (fun e=>uq (Subtype.ext e))
  have vs:=round_boundary_real_gives_disk_imaginary_sign qn diff nr (v.property.trans q.property.symm) (fun e=>vq (Subtype.ext e))
  have sep(x y:RoundEndIdealCircle r)(h:(0<g x ∧ g y<0) ∨ (0<g y ∧ g x<0)):
      RoundEndSpecifiedWindows d r (range γ) x y:=
    material_line_separates_any_prescribed_opposite_windows d rp target γ cg sl sr p q pq lp lq x y h
  rcases interchanged_ideal_endpoints_have_opposite_real_parameters rp B inv p q u v pq bp bq uv bu with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨g,ct,us.1.mpr a,vs.2.mpr b,gr,fun x y hx hy=>sep x y (Or.inl ⟨hx,hy⟩)⟩
  · exact ⟨fun z=> -g z,ct.neg,neg_pos.mpr (us.2.mpr b),neg_neg_of_pos (vs.1.mpr a),
      fun w=>neg_eq_zero.trans (gr w),fun x y hx hy=>sep x y (Or.inr ⟨neg_lt_zero.mp hy,neg_pos.mp hx⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_line_with_swapped_transverse_ends_has_two_signed_open_arcs
