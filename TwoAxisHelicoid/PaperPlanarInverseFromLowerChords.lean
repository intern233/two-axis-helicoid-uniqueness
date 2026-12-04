import TwoAxisHelicoid.RegularPlaneContainment
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric

/-- A lower chord bound on a smooth plane disk provides an actual
continuous inverse on the concentric image ball of the indicated radius. -/
theorem planar_chart_inverse_from_lower_chords {F:ℂ→ℂ} {r c:ℝ} (rp:0<r) (cp:0<c)
    (cf:ContinuousOn F (closedBall 0 r)) (smooth:∀ z∈ball 0 r,ContDiffAt ℝ 1 F z)
    (lower:∀ u∈closedBall (0:ℂ) r,∀ v∈closedBall (0:ℂ) r,c*dist u v≤dist (F u) (F v)) :
    ∃ J:ball (F 0) (c*r)→ℂ,Continuous J ∧ (∀ b,J b∈ball 0 r ∧ F (J b)=b) ∧
      ∀ b₁ b₂,c*dist (J b₁) (J b₂)≤dist (b₁:ℂ) b₂ := by
  let D:=closedBall (0:ℂ) r
  let B:=ball (F 0) (c*r)
  have zp:(0:ℂ)∈D:=mem_closedBall_self rp.le
  have inside{z:ℂ}(hz:z∈D)(fz:F z∈B):z∈ball 0 r:=by
    have gain:dist (F z) (F 0)<c*r:=fz
    exact mem_ball.mpr (lt_of_mul_lt_mul_left ((lower z hz 0 zp).trans_lt gain) cp.le)
  have openAt(z:ℂ)(hz:z∈ball 0 r):Filter.map F (𝓝 z)=𝓝 (F z):=by
    let T:=fderiv ℝ F z
    have der:HasFDerivAt F T z:=(smooth z hz).differentiableAt one_ne_zero |>.hasFDerivAt
    have small(v:ℂ):c*‖v‖≤‖T v‖:=by
      have limit:=((der.hasLineDerivAt v).tendsto_slope_zero_right).norm
      apply le_of_tendsto_of_tendsto (f:=fun _:ℝ=>c*‖v‖) tendsto_const_nhds limit
      have near:(fun t:ℝ=>z+t • v) ⁻¹' ball 0 r∈𝓝[>] 0:=by
        apply nhdsWithin_le_nhds
        have cont:Continuous (fun t:ℝ=>z+t • v):=continuous_const.add (continuous_id.smul continuous_const)
        exact cont.continuousAt.preimage_mem_nhds (by simpa only [zero_smul,add_zero] using isOpen_ball.mem_nhds hz)
      filter_upwards [near,self_mem_nhdsWithin] with t small tp
      have pos:0<t:=tp
      have bound:=lower (z+t • v) (ball_subset_closedBall small) z (ball_subset_closedBall hz)
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos pos,dist_eq_norm] at bound
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),←div_eq_inv_mul]
      apply (le_div_iff₀ pos).mpr
      linarith only [show c*‖v‖*t=c*(t*‖v‖) by ring,bound]
    have inj:Injective T:=by
      intro u v eq
      have bound:=small (u-v)
      rw [map_sub,eq,sub_self,norm_zero] at bound
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((nonpos_of_mul_nonpos_right bound cp)) (norm_nonneg _)))
    have sur:=LinearMap.surjective_of_injective (f:=T.toLinearMap) inj
    exact ((smooth z hz).hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sur)
  let f:D→ℂ:=fun z=>F z
  have cont:Continuous f:=continuousOn_iff_continuous_domRestrict.mp cf
  have inj:Injective f:=by
    intro u v eq
    have bound:=lower u u.property v v.property
    change F (u:ℂ)=F (v:ℂ) at eq
    rw [eq,dist_self] at bound
    exact Subtype.ext (dist_le_zero.mp ((nonpos_of_mul_nonpos_right bound cp)))
  let _ : CompactSpace D:=isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) r)
  have emb:=cont.isClosedEmbedding inj
  let E : Set B:=Subtype.val ⁻¹' range f
  have closed:IsClosed E:=emb.isClosed_range.preimage continuous_subtype_val
  have op:IsOpen E:=by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    obtain ⟨z,eq⟩:=hb
    change F (z:ℂ)=(b:ℂ) at eq
    have inner:z.val∈ball 0 r:=inside z.property (eq.symm ▸ b.property)
    have nb:range f∈𝓝 (F (z:ℂ)):=by
      rw [←openAt z inner]
      apply mem_of_superset (Filter.image_mem_map (isOpen_ball.mem_nhds inner))
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨⟨w,ball_subset_closedBall hw⟩,rfl⟩
    change Subtype.val ⁻¹' range f∈𝓝 b
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds (eq ▸ nb)
  let _ : PreconnectedSpace B:=Subtype.preconnectedSpace (convex_ball (F 0) (c*r)).isPreconnected
  have all:E=univ:=(show IsClopen E from ⟨closed,op⟩).eq_univ ⟨⟨F 0,mem_ball_self (mul_pos cp rp)⟩,⟨⟨0,zp⟩,rfl⟩⟩
  have sub(b:B):(b:ℂ)∈range f:=show b∈E from all ▸ mem_univ b
  let g:B → range f:=fun b=>⟨b,sub b⟩
  have cg:Continuous g:=continuous_subtype_val.subtype_mk _
  let H:=emb.isEmbedding.toHomeomorph
  let J:B→ℂ:=fun b=>(H.symm (g b):D).val
  have right(b:B):F (J b)=b:=congrArg Subtype.val (H.apply_symm_apply (g b))
  refine ⟨J,continuous_subtype_val.comp (H.symm.continuous.comp cg),fun b=>?_,?_⟩
  · exact ⟨inside (H.symm (g b)).property ((right b).symm ▸ b.property),right b⟩
  · intro b₁ b₂
    simpa only [right] using lower (J b₁) (H.symm (g b₁)).property (J b₂) (H.symm (g b₂)).property

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planar_chart_inverse_from_lower_chords
