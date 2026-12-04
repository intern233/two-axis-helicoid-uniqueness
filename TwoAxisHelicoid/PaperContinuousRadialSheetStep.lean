import TwoAxisHelicoid.PaperMultiplicativeLeafDiskLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- Low disk lifts of one radial log unit give a *jointly continuous*
step on all sufficiently low points, with the same low set preserved
at the far endpoint. -/
theorem continuous_radial_unit_step_of_low_disks {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(cp:Continuous P)(ch:Continuous h)(hp:∀y,0<h y)
    {δ η lam:ℝ}(dp:0<δ)(ep:0<η)(lp:0<lam)(small:lam<Real.exp 1)
    (loc:IsLocalHomeomorphOn P {v:M|h v<δ*‖P v‖})
    (disks:∀y:M,h y<η*‖P y‖→ ∃F:C(closedBall (0:ℂ) 1,M),F ⟨0,by simp⟩=y ∧
      ∀z,P (F z)=Complex.exp z*P y ∧ h (F z)≤lam*h y):
    ∃θ:ℝ,0<θ ∧
      let V:={v:M|h v<θ*‖P v‖}
      ∃F:C(unitInterval×V,M),(∀v:V,F (0,v)=v) ∧
        (∀(v:V)(t:unitInterval),P (F (t,v))=Complex.exp (t:ℂ)*P v ∧ h (F (t,v))≤lam*h v) ∧
        ∀v:V,F (1,v)∈V:=by
  let θ:=min η (δ/lam)
  have θp:0<θ:=lt_min ep (div_pos dp lp)
  refine ⟨θ,θp,?_⟩
  let V:={v:M|h v<θ*‖P v‖}
  let U:={v:M|h v<δ*‖P v‖}
  let j(t:unitInterval):closedBall (0:ℂ) 1:=⟨(t:ℂ),by
    simpa only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.2.1] using t.2.2⟩
  have cj:Continuous j:=(Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
  have get(v:V):∃f:C(unitInterval,M),f 0=v ∧
      ∀t,P (f t)=Complex.exp (t:ℂ)*P v ∧ h (f t)≤lam*h v:=by
    have vv:h v<θ*‖P v‖:=v.2
    obtain ⟨F,F0,spec⟩:=disks v (vv.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    exact ⟨⟨F ∘ j,F.continuous.comp cj⟩,F0,fun t=>spec (j t)⟩
  choose γ g0 gr using get
  have up(v:V)(t:unitInterval):‖P v‖≤‖P (γ v t)‖:=by
    rw [(gr v t).1,norm_mul,Complex.norm_exp,Complex.ofReal_re]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp t.2.1)
  have inside(t:unitInterval)(v:V):γ v t∈U:=by
    have hθ:h v<(δ/lam)*‖P v‖:=(show h v<θ*‖P v‖ from v.2).trans_le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have b:lam*h v<δ*‖P v‖:=by
      have hg:=mul_lt_mul_of_pos_left hθ lp
      have cancel:lam*(δ/lam)=δ:=by field_simp
      simpa only [←mul_assoc,cancel] using hg
    exact ((gr v t).2.trans_lt b).trans_le (mul_le_mul_of_nonneg_left (up v t) dp.le)
  let G:unitInterval×V→U:=fun z=>⟨γ z.2 z.1,inside _ _⟩
  let B:C(unitInterval×V,ℂ):=⟨fun z=>Complex.exp ((z.1:ℝ):ℂ)*P z.2,by
    exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).mul
      (cp.comp (continuous_subtype_val.comp continuous_snd))⟩
  have op:IsOpen U:=isOpen_lt ch (continuous_const.mul cp.norm)
  have cg:Continuous G:=(local_homeomorph_on_open_domain op loc).continuous_lift (T2Space.isSeparatedMap _)
    B (funext fun z=>(gr z.2 z.1).1) (continuous_induced_rng.mpr (by
      change Continuous (fun v:V=>γ v 0)
      simpa only [g0] using (continuous_subtype_val:Continuous (fun v:V=>(v:M)))))
    (fun v=>(γ v).continuous.subtype_mk _)
  let F:C(unitInterval×V,M):=⟨Subtype.val ∘ G,continuous_subtype_val.comp cg⟩
  refine ⟨F,g0,?_,?_⟩
  · intro v t;exact gr v t
  · intro v
    change h (γ v 1)<θ*‖P (γ v 1)‖
    rw [(gr v 1).1,norm_mul,Complex.norm_exp,Complex.ofReal_re]
    change h (γ v 1)<θ*(Real.exp 1*‖P v‖)
    have b:=mul_lt_mul_of_pos_left (show h v<θ*‖P v‖ from v.2) lp
    have pn:0<‖P v‖:=by
      by_contra! fail
      have e:‖P v‖=0:=le_antisymm fail (norm_nonneg _)
      have t:h v<θ*‖P v‖:=v.2
      rw [e,mul_zero] at t;exact lt_asymm t (hp v)
    have grow:=mul_lt_mul_of_pos_right small (mul_pos θp pn)
    exact (gr v 1).2.trans_lt (by nlinarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_radial_unit_step_of_low_disks
