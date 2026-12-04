import TwoAxisHelicoid.PaperRawSuperlinearAngularLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

def logAngularHorn (α X:ℝ):Set ℂ:={z | X < z.re ∧ |z.im| < z.re*z.re^α}

theorem isOpen_logAngularHorn {α:ℝ}(ap:0 < α)(X:ℝ):IsOpen (logAngularHorn α X):=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs (Complex.continuous_re.mul
      (Complex.continuous_re.rpow_const (fun _=>Or.inr ap.le))))

/-- Angular paths given separately at each point of the center ray
assemble into a simultaneous continuous lift of the full open horn. -/
theorem jointly_continuous_log_horn_lift {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(cp:Continuous P)(ch:Continuous h){α X δ:ℝ}
    (x1:1≤X)(_dp:0 < δ)(loc:IsLocalHomeomorphOn P {y:M|h y < δ*‖P y‖})
    (g:ℝ→M)(cg:ContinuousOn g (Ioi X))
    (room:∀x:ℝ,X < x → Real.exp (x/2) < δ*‖P (g x)‖)
    (curves:∀x:ℝ,X < x → ∃G:C(Icc (-1:ℝ) 1,M),G ⟨0,by constructor <;> norm_num⟩=g x ∧
      ∀t,P (G t)=Complex.exp ((x*x^α*(t:ℝ)) • I)*P (g x) ∧ h (G t)≤Real.exp (x/2)):
    ∃F:C(unitInterval×logAngularHorn α X,M),
      (∀z:logAngularHorn α X,F (0,z)=g (z:ℂ).re) ∧
      ∀(t:unitInterval)(z:logAngularHorn α X),
        P (F (t,z))=Complex.exp (((t:ℝ)*(z:ℂ).im) • I)*P (g (z:ℂ).re) ∧
        h (F (t,z))≤Real.exp ((z:ℂ).re/2) ∧ h (F (t,z)) < δ*‖P (F (t,z))‖:=by
  let E:=↥(logAngularHorn α X)
  let x(z:E):=z.val.re
  let y(z:E):=z.val.im
  have cx:Continuous x:=Complex.continuous_re.comp continuous_subtype_val
  have cy:Continuous y:=Complex.continuous_im.comp continuous_subtype_val
  have sx(z:E):X < x z:=z.2.1
  have cxg:Continuous (fun z:E=>g (x z)):=continuous_iff_continuousAt.mpr
    (fun z=>(cg _ (sx z)).continuousAt (isOpen_Ioi.mem_nhds (sx z)) |>.comp cx.continuousAt)
  let R(z:E):=x z*(x z)^α
  have rp(z:E):0 < R z:=by have p:=zero_lt_one.trans (x1.trans_lt (sx z));exact mul_pos p (Real.rpow_pos_of_pos p _)
  have bound(z:E):|y z| < R z:=z.2.2
  choose G g0 gr using (fun z:E=>curves (x z) (sx z))
  let d(t:unitInterval)(z:E):Icc (-1:ℝ) 1:=⟨(t:ℝ)*y z/R z,by
    apply abs_le.mp
    rw [abs_div,abs_mul,abs_of_nonneg t.2.1,abs_of_pos (rp z)]
    apply (div_le_one (rp z)).mpr
    exact (mul_le_mul_of_nonneg_right t.2.2 (abs_nonneg _)).trans (by rw [one_mul];exact (bound z).le)⟩
  have cd(z:E):Continuous (fun t:unitInterval=>d t z):=(continuous_subtype_val.mul_const _ |>.div_const _).subtype_mk _
  let γ(t:unitInterval)(z:E):=G z (d t z)
  have gstart(z:E):γ 0 z=g (x z):=by
    have e:d 0 z=⟨0,by constructor <;> norm_num⟩:=Subtype.ext (by change 0*y z/R z=0;ring)
    exact (congrArg (G z) e).trans (g0 z)
  have cover(t:unitInterval)(z:E):P (γ t z)=Complex.exp (((t:ℝ)*y z) • I)*P (g (x z)):=by
    have eq:R z*(d t z:ℝ)=(t:ℝ)*y z:=by change R z*((t:ℝ)*y z/R z)=_;field_simp [(rp z).ne']
    exact (gr z (d t z)).1.trans (by change Complex.exp ((R z*(d t z:ℝ)) • I)*_= _;rw [eq])
  have bd(t:unitInterval)(z:E):h (γ t z)≤Real.exp (x z/2):=(gr z (d t z)).2
  have inside(t:unitInterval)(z:E):h (γ t z) < δ*‖P (γ t z)‖:=by
    have eq:‖P (γ t z)‖=‖P (g (x z))‖:=by rw [cover,norm_mul,Complex.norm_exp];simp
    rw [eq];exact (bd t z).trans_lt (room _ (sx z))
  let U:={v:M|h v < δ*‖P v‖}
  let H:unitInterval×E→U:=fun p=>⟨γ p.1 p.2,inside _ _⟩
  let base:C(unitInterval×E,ℂ):=⟨fun p=>Complex.exp (((p.1:ℝ)*y p.2) • I)*P (g (x p.2)),by
    exact (Complex.continuous_exp.comp (((continuous_subtype_val.comp continuous_fst).mul
      (cy.comp continuous_snd)).smul continuous_const)).mul ((cp.comp cxg).comp continuous_snd)⟩
  have op:IsOpen U:=isOpen_lt ch (continuous_const.mul cp.norm)
  have cH:Continuous H:=(local_homeomorph_on_open_domain op loc).continuous_lift (T2Space.isSeparatedMap _)
    base (funext fun p=>cover _ _) (continuous_induced_rng.mpr (by
      change Continuous (fun z:E=>γ 0 z)
      simp_rw [gstart];exact cxg)) (fun z=>((G z).continuous.comp (cd z)).subtype_mk _)
  refine ⟨⟨Subtype.val ∘ H,continuous_subtype_val.comp cH⟩,gstart,?_⟩
  exact fun t z=>⟨cover t z,bd t z,inside t z⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.jointly_continuous_log_horn_lift
