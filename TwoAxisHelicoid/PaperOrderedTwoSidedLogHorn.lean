import TwoAxisHelicoid.PaperJointLogHornContinuation
import TwoAxisHelicoid.PaperLocalProjectionPathOrder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- A pair of ordered center-ray sheets having superlinear angular
continuation determines ordered graphs on the entire two-sided horn. -/
theorem ordered_two_sided_log_horn {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(cp:Continuous P)(ch:Continuous h){α X δ:ℝ}
    (x1:1≤X)(dp:0 < δ)(loc:IsLocalHomeomorphOn P {y:M|h y < δ*‖P y‖})
    (separate:∀u v:M,P u=P v → h u=h v → u=v)
    (a b:ℝ→M)(ca:ContinuousOn a (Ioi X))(cb:ContinuousOn b (Ioi X))
    (init:∀x:ℝ,X < x → P (a x)=P (b x) ∧ h (a x) < h (b x) ∧
      h (a x)≤Real.exp (x/4) ∧ h (b x)≤Real.exp (x/4) ∧ Real.exp x≤‖P (a x)‖)
    (room:∀x:ℝ,X < x → Real.exp (x/2) < δ*Real.exp x)
    (curves:∀x:ℝ,X < x → ∀y:M,h y≤Real.exp (x/4) → Real.exp x≤‖P y‖ →
      ∃G:C(Icc (-1:ℝ) 1,M),G ⟨0,by constructor <;> norm_num⟩=y ∧
        ∀t,P (G t)=Complex.exp ((x*x^α*(t:ℝ)) • I)*P y ∧ h (G t)≤Real.exp (x/2)):
    ∃A B:C(logAngularHorn α X,M),∀z:logAngularHorn α X,
        P (A z)=Complex.exp ((z:ℂ).im • I)*P (a (z:ℂ).re) ∧
        P (B z)=P (A z) ∧ h (A z) < h (B z) ∧ h (B z)≤Real.exp ((z:ℂ).re/2) ∧
        ((z:ℂ).im=0 → A z=a (z:ℂ).re ∧ B z=b (z:ℂ).re):=by
  have lift(g:ℝ→M)(cg:ContinuousOn g (Ioi X))
      (hg:∀x:ℝ,X < x → h (g x)≤Real.exp (x/4) ∧ Real.exp x≤‖P (g x)‖):=jointly_continuous_log_horn_lift P h cp ch
    (α:=α) x1 dp loc g cg (fun x hx=>(room x hx).trans_le (mul_le_mul_of_nonneg_left (hg x hx).2 dp.le))
    (fun x hx=>curves x hx (g x) (hg x hx).1 (hg x hx).2)
  obtain ⟨F,f0,fg⟩:=lift a ca (fun x hx=>⟨(init x hx).2.2.1,(init x hx).2.2.2.2⟩)
  obtain ⟨G,g0,gg⟩:=lift b cb (fun x hx=>⟨(init x hx).2.2.2.1,(init x hx).1 ▸ (init x hx).2.2.2.2⟩)
  let E:=↥(logAngularHorn α X)
  let U:={v:M|h v < δ*‖P v‖}
  have op:IsOpen U:=isOpen_lt ch (continuous_const.mul cp.norm)
  let stop(F:C(unitInterval×E,M)):C(E,M):=⟨fun z=>F (1,z),F.continuous.comp (Continuous.prodMk_right 1)⟩
  let path(F:C(unitInterval×E,M))(z:E):C(unitInterval,M):=⟨fun t=>F (t,z),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨stop F,stop G,?_⟩
  intro z
  have eq(t:unitInterval):P (F (t,z))=P (G (t,z)):=by rw [(fg t z).1,(gg t z).1,(init _ z.2.1).1]
  have ord:=same_projection_paths_preserve_height_order P h ch U op loc separate (path F z) (path G z)
    (fun t=>(fg t z).2.2) (fun t=>(gg t z).2.2) eq (by
      change h (F (0,z)) < h (G (0,z))
      rw [f0,g0];exact (init _ z.2.1).2.1)
  refine ⟨by
    have e:= (fg 1 z).1
    change P (F (1,z))=Complex.exp (((1:ℝ)*(z:ℂ).im) • I)*P (a (z:ℂ).re) at e
    change P (F (1,z))=Complex.exp ((z:ℂ).im • I)*P (a (z:ℂ).re)
    simpa only [one_mul] using e,(eq 1).symm,ord 1,(gg 1 z).2.1,?_⟩
  intro zero
  have fixed(H:C(unitInterval×E,M))(v:M)(start:H (0,z)=v)
      (inside:∀t,H (t,z)∈U)(same:∀t,P (H (t,z))=P v):H (1,z)=v:=by
    let J:unitInterval→U:=fun t=>⟨H (t,z),inside t⟩
    have cj:Continuous J:=(path H z).continuous.subtype_mk _
    have e:J=(fun _=>J 0):=(T2Space.isSeparatedMap (fun v:U=>P v)).eq_of_comp_eq
      (local_homeomorph_on_open_domain op loc).isLocallyInjective cj continuous_const
      (funext fun t=>(same t).trans (same 0).symm) 0 rfl
    exact (congrArg Subtype.val (congrFun e 1)).trans start
  exact ⟨fixed F _ (f0 z) (fun t=>(fg t z).2.2) (fun t=>by simpa only [zero,mul_zero,zero_smul,Complex.exp_zero,one_mul] using (fg t z).1),
    fixed G _ (g0 z) (fun t=>(gg t z).2.2) (fun t=>by simpa only [zero,mul_zero,zero_smul,Complex.exp_zero,one_mul] using (gg t z).1)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ordered_two_sided_log_horn
