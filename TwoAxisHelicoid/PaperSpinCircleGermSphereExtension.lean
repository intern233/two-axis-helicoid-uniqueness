import TwoAxisHelicoid.PaperSpinCircleSignedLift
import TwoAxisHelicoid.PaperSpinFullCollarGermExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "R2" => ℝ × ℝ

theorem SpinUnitCircleGerm.extend_sphere (E:SpinUnitCircleGerm):
    ∃ (D:SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere) (δ:ℝ),0<δ ∧
      ∀z:ℂ,z≠0→|Real.log ‖z‖|≤δ→D (SpinRiemannSphere.finite z)=SpinRiemannSphere.finite (E.coord z):=by
  obtain ⟨d,F,unit,cF,act,step⟩:=E.physical_center_lift
  obtain ⟨e,ep,dom⟩:=E.lift_domain_strip F cF act step
  let H:=E.lift F
  have mid (x:ℝ):E.liftDomain F (x,0):=dom _ (by simpa using ep)
  have sm (p:R2) (h:|p.2|<e):ContDiffAt ℝ ∞ H p:=E.lift_regularity F cF (dom _ h)
  have zero (x:ℝ):(H (x,0)).2=0:=congrArg Prod.snd (E.lift_center F act x)
  obtain ⟨a,b,deck,ang,rad⟩:=spinCollar_choose_signs H unit (fun x=>E.lift_regularity F cF (mid x))
    (fun x=>E.lift_injective_derivative F cF (mid x)) zero (E.lift_deck F step)
  let H':=spinSignedPolar a b ∘ H
  have clear (x:ℝ):(H' (x,0)).2=0:=by change spinSignedCoordinate b (H (x,0)).2=0;rw [zero];cases b <;> simp [spinSignedCoordinate]
  obtain ⟨u,up,K,kd,eq,fix⟩:=spinCollar_extend_positive_germ H' ep (fun p h=>(spinSignedPolar_smooth a b).contDiffAt.comp p (sm p h))
    (fun m p _=>deck m p) clear ang rad
  let G:=spinPolarSphereDiffeomorphism K kd e fix
  let D:=G.trans (spinPolarReflection a b)
  refine ⟨D,min u (e/2),lt_min up (half_pos ep),?_⟩
  intro z nz clos
  let p:=spinLogPolarPrincipal z
  have proj:spinLogPolarExp p=z:=spinLogPolar_section nz
  have es:p.2=Real.log ‖z‖:=Complex.log_re z
  have qbound:|p.2| ≤ min u (e/2):=es ▸ clos
  have small:|p.2|<e:=(qbound.trans (min_le_right _ _)).trans_lt (half_lt_self ep)
  calc D (SpinRiemannSphere.finite z)=spinPolarReflection a b (G (SpinRiemannSphere.finite (spinLogPolarExp p))):=by rw [proj];rfl
       _=spinPolarReflection a b (SpinRiemannSphere.finite (spinLogPolarExp (K p))):=congrArg (spinPolarReflection a b) (spinPolarSphere_projection K kd e fix p)
       _=SpinRiemannSphere.finite (spinLogPolarExp (spinSignedPolar a b (K p))):=spinPolarReflection_projects _ _ _
       _=SpinRiemannSphere.finite (spinLogPolarExp (H p)):=by
         rw [eq p (qbound.trans (min_le_left _ _))]
         exact congrArg (fun v=>SpinRiemannSphere.finite (spinLogPolarExp v)) (spinSignedPolar_involutive a b (H p))
       _=SpinRiemannSphere.finite (E.coord z):=congrArg SpinRiemannSphere.finite ((E.lift_projects F (dom _ small)).trans (congrArg E.coord proj))

theorem SpinUnitCircleGerm.extend_germs (E:SpinUnitCircleGerm):
    ∃D:SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere,∀z∈sphere (0:ℂ) 1,
      (D ∘ SpinRiemannSphere.finite)=ᶠ[𝓝 z] SpinRiemannSphere.finite ∘ E.coord:=by
  obtain ⟨D,e,ep,agree⟩:=E.extend_sphere
  refine ⟨D,fun z hz=>?_⟩
  have unit:‖z‖=1:=by simpa only [mem_sphere,dist_zero_right] using hz
  have nz:z≠0:=norm_pos_iff.mp (unit.symm ▸ zero_lt_one)
  have ok:|Real.log ‖z‖|<e:=by rw [unit,Real.log_one,abs_zero];exact ep
  have c:ContinuousAt (fun w:ℂ=>|Real.log ‖w‖|) z:=((Real.continuousAt_log (norm_ne_zero_iff.mpr nz)).comp (f:=fun w:ℂ=>‖w‖) continuous_norm.continuousAt).abs
  filter_upwards [isOpen_compl_singleton.mem_nhds nz,c.eventually_lt_const ok] with w hw q using agree w hw q.le

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinUnitCircleGerm.extend_sphere
#print axioms TwoAxisHelicoid.Paper.SpinUnitCircleGerm.extend_germs
