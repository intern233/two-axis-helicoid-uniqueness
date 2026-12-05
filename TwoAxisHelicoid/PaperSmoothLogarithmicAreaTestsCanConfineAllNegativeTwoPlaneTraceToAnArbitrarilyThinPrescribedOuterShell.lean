import TwoAxisHelicoid.PaperRadialLogTwoPlaneDensity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace TwoAxisHelicoid.Paper.ThinPhysicalShell
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

private theorem hessian_slice_smooth {F:ℝ → E3 → ℝ} {z:ℝ×E3}
    (sm:ContDiffAt ℝ ∞ (uncurry F) z) :
    ContDiffAt ℝ ∞ (fun q:ℝ×E3=>fderiv ℝ (fderiv ℝ (F q.1)) q.2) z := by
  let G:=fun (t:ℝ) (v:E3)=>fderiv ℝ (F t) v
  have lift {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
      {P:ℝ → E3 → B} (h:ContDiffAt ℝ ∞ (uncurry P) z) :
      ContDiffAt ℝ ∞ (fun q:ℝ×E3=>fderiv ℝ (P q.1) q.2) z := by
    have h₂:ContDiffAt ℝ ∞ (uncurry (fun (q:ℝ×E3) (w:E3)=>P q.1 w)) (z,z.2):=
      h.comp (z,z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact h₂.fderiv contDiffAt_snd (by simp)
  exact lift (P:=G) (lift (P:=F) sm)

/-- A single outer truncation gives uniform bounds as the logarithmic core
shrinks. On the inner ball the Hessian trace detects area at scale `r`;
all possible negative trace is confined to a fixed compact annulus. -/
theorem compact_physical_log_density_tests_in_any_fixed_outer_shell (p:E3) {R t:ℝ} (Rp:0<R) (ht:1<t) :
    ∃ B:ℝ, 0≤B ∧ ∀ r : ℝ,0<r → r≤R → ∃ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ ∧
      tsupport ψ⊆closedBall p (t*R) ∧ HasCompactSupport ψ ∧
      ∀y v w:E3,inner ℝ v w=0 → ‖v‖=‖w‖  → 
        let H:=fderiv ℝ (fderiv ℝ ψ) y
        (dist y p<R → 4*r^2/(r^2+‖y-p‖^2)^2*‖v‖^2≤H v v+H w w) ∧
        (R≤dist y p →  -(B*‖v‖^2)≤H v v+H w w) ∧
        (t*R<dist y p → H v v+H w w=0) := by
  let χ:ContDiffBump p:=⟨R,t*R,Rp,by nlinarith [mul_pos (sub_pos.mpr ht) Rp]⟩
  let F:=fun (t:ℝ) (y:E3)=>χ y*physicalRadialLog p t y
  let K:Set E3:=closedBall p (t*R) \ ball p R
  have kc:IsCompact K:=(isCompact_closedBall p (t*R)).diff isOpen_ball
  let C:Set (ℝ×E3):=Icc 0 R ×ˢ K
  have sc:IsCompact C:=isCompact_Icc.prod kc
  let Q:=fun z:ℝ×E3=>fderiv ℝ (fderiv ℝ (F z.1)) z.2
  have smoothOn(z:ℝ×E3)(hz:z∈C):ContDiffAt ℝ ∞ (uncurry F) z:=by
    have outside:=hz.2.2
    have diff:z.2-p≠0:=by
      intro eq
      exact outside ((sub_eq_zero.mp eq) ▸ mem_ball_self Rp)
    have den:z.1^2+inner ℝ (z.2-p) (z.2-p)≠0:=by
      rw [real_inner_self_eq_norm_sq]
      positivity [norm_pos_iff.mpr diff]
    have V:ContDiffAt ℝ ∞ (fun z:ℝ×E3=>z.2-p) z:=contDiffAt_snd.sub contDiffAt_const
    have b:ContDiffAt ℝ ∞ (fun z:ℝ×E3=>z.1^2+inner ℝ (z.2-p) (z.2-p)) z:=
      (contDiffAt_fst.pow 2).add (V.inner ℝ V)
    exact (χ.contDiff.contDiffAt.comp z contDiffAt_snd).mul (b.log den)
  have cq₀:ContinuousOn Q C:=fun z hz=>(hessian_slice_smooth (F:=F) (smoothOn z hz)).continuousAt.continuousWithinAt
  let Eset:Set ((ℝ×E3)×E3):=C ×ˢ closedBall (0:E3) 1
  have ec:IsCompact Eset:=sc.prod (isCompact_closedBall _ _)
  let eval:=fun z:(ℝ×E3)×E3=>Q z.1 z.2 z.2
  have ch:ContinuousOn eval Eset :=
    (((cq₀.comp continuous_fst.continuousOn (fun _ h=>h.1)).clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)
  obtain ⟨b,_,hb⟩:=(ec.image_of_continuousOn ch).isBounded.exists_pos_norm_le
  refine ⟨2*max b 0,by positivity,?_⟩
  intro r rp rR
  have smooth:ContDiff ℝ ∞ (F r):=χ.contDiff.mul (physicalRadialLog_smooth p rp)
  have supp:tsupport (F r)⊆closedBall p (t*R):=by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hyχ:y∈support (χ:E3 → ℝ):=fun h=>(hy (show F r y=0 by simp [F,h]))
    exact ball_subset_closedBall (by simpa only [χ.support_eq] using hyχ : y∈ball p χ.rOut)
  refine ⟨F r,smooth,supp,(isCompact_closedBall p _).of_isClosed_subset (isClosed_tsupport _) supp,?_⟩
  intro y v w ort same
  let H:=fderiv ℝ (fderiv ℝ (F r)) y
  have vanish (far:t*R<dist y p):H=0:=by
    have off:y∉tsupport (F r):=fun h=>(not_lt_of_ge (supp h)) far
    have g:=notMem_tsupport_iff_eventuallyEq.mp off
    simpa using (g.fderiv (𝕜:=ℝ)).fderiv_eq
  refine ⟨?_,?_,?_⟩
  · intro small
    have g:F r=ᶠ[𝓝 y] physicalRadialLog p r:=by
      filter_upwards [isOpen_ball.mem_nhds (show y∈ball p R from small)] with x hx
      simp only [F,χ.one_of_mem_closedBall (ball_subset_closedBall hx : x∈closedBall p χ.rIn),one_mul]
    rw [(g.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)]
    exact physicalRadialLog_trace_lower p rp y v w ort same
  · intro lower
    by_cases upper:dist y p≤t*R
    · have z:(r,y)∈C:=⟨⟨rp.le,rR⟩,upper,not_lt.mpr lower⟩
      have one(u:E3): ‖H u u‖≤max b 0*‖u‖^2:=by
        by_cases un:u=0
        · simp [un]
        have up:0<‖u‖:=norm_pos_iff.mpr un
        let t:=‖u‖⁻¹ • u
        have unit:‖t‖=1:=by simp [t,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr up.le),up.ne']
        have live:((r,y),t)∈Eset:=⟨z,mem_closedBall_zero_iff.mpr unit.le⟩
        have sub:‖H t t‖≤max b 0:=(hb _ ⟨((r,y),t),live,rfl⟩).trans (le_max_left _ _)
        have back:‖u‖ • t=u:=smul_inv_smul₀ up.ne' u
        have scale:H u u=‖u‖^2*(H t t):=by
          conv_lhs=>rw [←back]
          simp only [map_smul,smul_apply,smul_eq_mul]
          ring
        rw [scale,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
        exact mul_le_mul_of_nonneg_right sub (sq_nonneg _)
      have vbd:=abs_le.mp (one v)
      have wbd:=abs_le.mp (one w)
      change _≤H v v+H w w
      rw [←same] at wbd
      linarith [vbd.1,wbd.1]
    · rw [show fderiv ℝ (fderiv ℝ (F r)) y=0 from vanish (lt_of_not_ge upper)]
      simp;positivity
  · intro far
    rw [show fderiv ℝ (fderiv ℝ (F r)) y=0 from vanish far]
    simp
end TwoAxisHelicoid.Paper.ThinPhysicalShell
#print axioms TwoAxisHelicoid.Paper.ThinPhysicalShell.compact_physical_log_density_tests_in_any_fixed_outer_shell
