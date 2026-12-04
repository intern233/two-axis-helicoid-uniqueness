import TwoAxisHelicoid.PaperSpinQuarticLobeEndGerms

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric
open scoped Manifold ContDiff

theorem spinQuarticLobe_exteriorArcs {a e:ℝ} (n:Bool) (ap:0<a) (small:(3*a)^2<1/4) :
    let A:=spinSaddlePhysicalArm spinPlanarSaddleChart a e true
    ∃ P:SpinExteriorArc (A n) (A (!n)) a,P.path '' Icc 0 1 =
      spinQuarticLobe (!n) '' Icc (-spinQuarticLobeLimit (3*a)) (spinQuarticLobeLimit (3*a)) := by
  dsimp only
  let L (t:ℝ):=3*a+t
  let R (t:ℝ):=3*a+(1-t)
  have sl:ContDiff ℝ ∞ L:=contDiff_const.add contDiff_id
  have sr:ContDiff ℝ ∞ R:=contDiff_const.add (contDiff_const.sub contDiff_id)
  have dl (t:ℝ):HasDerivAt L 1 t:=(hasDerivAt_id t).const_add _
  have dr (t:ℝ):HasDerivAt R (-1) t:=((hasDerivAt_id t).const_sub 1).const_add _
  have l₀:L 0=3*a:=by simp [L]
  have r₁:R 1=3*a:=by simp [R]
  have okL:∀ᶠ t in 𝓝 (0:ℝ),2*a<L t ∧ (L t)^2<1/4:=
    by
    have hi:∀ᶠ t in 𝓝 (0:ℝ),2*a<L t:=sl.continuous.continuousAt (Ioi_mem_nhds (by rw [l₀];linarith))
    have hs:∀ᶠ t in 𝓝 (0:ℝ),(L t)^2<1/4:=(sl.continuous.pow 2).continuousAt (Iio_mem_nhds (by change (L 0)^2<1/4;rw [l₀];exact small))
    exact hi.and hs
  have okR:∀ᶠ t in 𝓝 (1:ℝ),2*a<R t ∧ (R t)^2<1/4:=
    by
    have hi:∀ᶠ t in 𝓝 (1:ℝ),2*a<R t:=sr.continuous.continuousAt (Ioi_mem_nhds (by rw [r₁];linarith))
    have hs:∀ᶠ t in 𝓝 (1:ℝ),(R t)^2<1/4:=(sr.continuous.pow 2).continuousAt (Iio_mem_nhds (by change (R 1)^2<1/4;rw [r₁];exact small))
    exact hi.and hs
  let F (t:ℝ):= -spinQuarticLobeLimit (L t)
  let G (t:ℝ):= spinQuarticLobeLimit (R t)
  have ff:∀ᶠ t in 𝓝 0,ContDiffAt ℝ ∞ F t ∧ 0<deriv F t:=by
    filter_upwards [okL] with t ht
    have sy:=spinQuarticLobeLimit_smooth ht.2
    have dd:HasDerivAt F (-(deriv spinQuarticLobeLimit (L t)*1)) t:=(((sy.differentiableAt (by simp)).hasDerivAt.comp t (dl t)).neg)
    exact ⟨(sy.comp t sl.contDiffAt).neg,dd.deriv ▸ by linarith [spinQuarticLobeLimit_decreasing (by linarith : 0<L t) ht.2]⟩
  have gg:∀ᶠ t in 𝓝 1,ContDiffAt ℝ ∞ G t ∧ 0<deriv G t:=by
    filter_upwards [okR] with t ht
    have sy:=spinQuarticLobeLimit_smooth ht.2
    have dd:HasDerivAt G (deriv spinQuarticLobeLimit (R t)*(-1)) t:=((sy.differentiableAt (by simp)).hasDerivAt.comp t (dr t))
    exact ⟨sy.comp t sr.contDiffAt,dd.deriv ▸ by linarith [spinQuarticLobeLimit_decreasing (by linarith : 0<R t) ht.2]⟩
  let d:=spinQuarticLobeLimit (3*a)
  have dp:0<d:=spinQuarticLobeLimit_pos _
  have f0:F 0= -d:=by dsimp [F,d];rw [l₀]
  have g1:G 1=d:=congrArg spinQuarticLobeLimit r₁
  obtain ⟨H,hf,hg,jets,mono⟩:=spin_join_increasing_parameter_germs (show F 0<G 1 by rw [f0,g1];linarith) ff gg
  have h0:H 0= -d:=hf.self_of_nhds.trans f0
  have h1:H 1=d:=hg.self_of_nhds.trans g1
  have ord:(0:ℝ)≤1:=by norm_num
  have rangeH:H '' Icc 0 1=Icc (-d) d:=by
    rw [←h0,←h1]
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨mono.monotoneOn (left_mem_Icc.mpr ord) ht ht.1,mono.monotoneOn ht (right_mem_Icc.mpr ord) ht.2⟩
    · exact intermediate_value_Icc ord (fun t ht=>(jets t ht).1.continuousAt.continuousWithinAt)
  have inside {t:ℝ} (ht:t∈Icc 0 1):(H t)^2<1:=by
    have dlim:d^2<1:=(spinQuarticLobeLimit_sq _).trans_lt (spinQuarticLobeDenom_bounds (show 0<3*a by positivity) small).2
    have bd:H t∈Icc (-d) d:=rangeH ▸ mem_image_of_mem H ht
    have cmp:|H t|^2≤d^2:=(sq_le_sq₀ (abs_nonneg _) dp.le).mpr (abs_le.mpr bd)
    rw [sq_abs] at cmp
    exact cmp.trans_lt dlim
  let Z:=spinQuarticLobe (!n)
  refine ⟨⟨Z ∘ H,?_,?_,?_,?_⟩,?_⟩
  · filter_upwards [okL,hf] with t ht eq
    exact (congrArg Z eq).trans (spinQuarticLobeLimit_arm n ap ht.1 ht.2).1
  · filter_upwards [okR,hg] with t ht eq
    have rr:-(R t)= -(3*a)+(t-1):=by dsimp [R];ring
    exact (congrArg Z eq).trans (rr ▸ (spinQuarticLobeLimit_arm n ap ht.1 ht.2).2)
  · intro t ht
    exact (spinQuarticLobe_regular (!n) (inside ht)).reparam (jets t ht).1 (jets t ht).2.ne'
  · intro x hx y hy eq
    apply mono.injOn hx hy
    exact (spinQuarticLobe_read (!n) (inside hx)).symm.trans ((congrArg spinQuarticLobeRead eq).trans (spinQuarticLobe_read (!n) (inside hy)))
  · exact (Set.image_comp Z H (Icc 0 1)).trans (congrArg (Set.image Z) rangeH)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuarticLobe_exteriorArcs
