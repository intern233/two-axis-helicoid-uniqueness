import TwoAxisHelicoid.OneEndedBallExterior
import TwoAxisHelicoid.OrderedProperCover
import TwoAxisHelicoid.PaperTransverseLeafProjection
import Mathlib.Topology.LocalAtTarget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- A proper plane projection locally invertible above a given radius cannot
enclose a compact component of the exterior on a one-ended surface. -/
theorem proper_projection_exterior_preconnected {M:Type*} [TopologicalSpace M] [T2Space M]
    (tails:HasConnectedCompactTails M) (G:M→ℂ) (proper:IsProperMap G) {r:ℝ} (rp:0≤r)
    (loc:IsLocalHomeomorphOn G {q|r<‖G q‖}):IsPreconnected {q|r<‖G q‖}:=by
  apply one_ended_superlevel_preconnected tails proper.continuous.norm r
  · exact proper.isCompact_preimage (K:=closedBall (0:ℂ) r) (isCompact_closedBall _ _) |>.of_isClosed_subset
      (isClosed_le proper.continuous.norm continuous_const) (by intro q h;simpa only [mem_preimage,mem_closedBall,dist_zero_right] using (show ‖G q‖≤r from h))
  · intro K compact edge q hq
    by_contra! above
    obtain ⟨p,hp,maximal⟩:=compact.exists_isMaxOn ⟨q,hq⟩ proper.continuous.norm.continuousOn
    have large:r<‖G p‖:=lt_of_lt_of_le above (maximal hq)
    have interiorP:p∈interior K:=by
      by_contra missed
      exact large.not_ge (edge p ⟨subset_closure hp,missed⟩)
    obtain ⟨e,he,eq⟩:=loc p large
    have y:G p∈e.target:=eq ▸ e.map_source he
    have inv:e.symm (G p)=p:=eq ▸ e.left_inv he
    have nb:e.symm ⁻¹' interior K∈𝓝 (G p):=(e.continuousAt_symm y).preimage_mem_nhds (inv.symm ▸ isOpen_interior.mem_nhds interiorP)
    obtain ⟨ε,pos,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem nb (e.open_target.mem_nhds y))
    have normpos:0<‖G p‖:=rp.trans_lt large
    let a:=ε/(2*‖G p‖)
    have ap:0<a:=by dsimp [a];positivity
    let z:=(1+a) • G p
    have zclose:z∈ball (G p) ε:=by
      rw [mem_ball,dist_eq_norm,show z-G p=a • G p by change (1+a) • G p-G p=a • G p;rw [add_smul,one_smul];abel,norm_smul,Real.norm_of_nonneg ap.le]
      dsimp [a]
      field_simp
      nlinarith
    obtain ⟨inK,target⟩:=sub zclose
    have whole:G (e.symm z)=z:=by rw [eq,e.right_inv target]
    have high:=maximal (interior_subset inK)
    change ‖G (e.symm z)‖≤‖G p‖ at high
    rw [whole,show z=(1+a) • G p from rfl,norm_smul,Real.norm_of_nonneg (by linarith : 0≤1+a)] at high
    nlinarith only [high,mul_pos ap normpos]
/-- A real height which separates projection fibers rules out multiple sheets
over the full exterior, without a hypothesis on their number. -/
theorem proper_projection_one_ended_exterior_injective {M:Type*} [TopologicalSpace M] [T2Space M]
    (tails:HasConnectedCompactTails M) (G:M→ℂ) (proper:IsProperMap G) {r:ℝ} (rp:0≤r)
    (loc:IsLocalHomeomorphOn G {q|r<‖G q‖}) (h:M→ℝ) (hc:Continuous h)
    (sep:∀p q,G p=G q→h p=h q→p=q):InjOn G {q|r<‖G q‖}:=by
  let Ω:={z:ℂ|r<‖z‖}
  let U:=G ⁻¹' Ω
  have opΩ:IsOpen Ω:=isOpen_lt continuous_const continuous_norm
  have op:IsOpen U:=opΩ.preimage proper.continuous
  let _ : PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp (proper_projection_exterior_preconnected tails G proper rp loc)
  let f:=Ω.restrictPreimage G
  have pr:IsProperMap f:=proper.restrictPreimage Ω
  have base:IsLocalHomeomorph ((Subtype.val:Ω→ℂ) ∘ f):=local_homeomorph_on_open_domain op loc
  have lf:IsLocalHomeomorph f:=base.of_comp opΩ.isOpenEmbedding_subtypeVal.isLocalHomeomorph pr.continuous
  have inj:=connected_ordered_proper_local_homeomorph_injective pr (hc.comp (continuous_subtype_val (p:=fun q:M=>q∈U))) lf
    (fun p q gp eh=>Subtype.ext (sep p q (congrArg Subtype.val gp) eh))
  intro p hp q hq eq
  exact congrArg Subtype.val (inj (a₁:=(⟨p,hp⟩:U)) (a₂:=(⟨q,hq⟩:U)) (Subtype.ext eq))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_projection_exterior_preconnected
#print axioms TwoAxisHelicoid.Paper.proper_projection_one_ended_exterior_injective

