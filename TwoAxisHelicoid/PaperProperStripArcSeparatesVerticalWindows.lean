import TwoAxisHelicoid.PaperTwoEndedArcClosedInsideOpenStrip
import Mathlib.Topology.Connected.LocallyPathConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped unitInterval Topology
/-- An arbitrary continuous curve through the open horizontal strip whose
ends limit to the left and right endpoints separates neighborhoods of the
two ideal vertical endpoints. No Jordan or simplicity assumption is used. -/
theorem two_ended_disk_arc_separates_opposite_vertical_windows
    (F:ℝ→ℂ) (cf:Continuous F) (lo:Tendsto F atBot (𝓝 (-1))) (hi:Tendsto F atTop (𝓝 1))
    (mid:∀t:ℝ,-1<(F t).im ∧ (F t).im<1):
    ∃U∈𝓝 Complex.I,∃V∈𝓝 (-Complex.I),∀K:Set ℂ,IsPreconnected K→(∀z∈K,-1<z.re ∧ z.re<1)→Disjoint K (range F)→
      (K∩U).Nonempty→¬(K∩V).Nonempty:=by
  let H:={z:ℂ|-1<z.re ∧ z.re<1}
  let D:=H ∩ (closure (range F))ᶜ
  have op:IsOpen D:=((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).inter isClosed_closure.isOpen_compl
  have cl:=closure_range_real_curve_with_two_limits F cf lo hi
  have endpoints{z:ℂ}(zr:z.re=0)(zi:z.im=1 ∨ z.im= -1):z∈D:=by
    refine ⟨⟨by rw [zr];norm_num,by rw [zr];norm_num⟩,?_⟩
    intro zc
    rcases cl zc with ⟨t,eq⟩|eq|eq
    · have atZ:=mid t
      rw [eq] at atZ
      rcases zi with pos|neg <;> linarith [atZ.1,atZ.2]
    · subst z;norm_num at zr
    · have h:z=(1:ℂ):=eq
      subst z;norm_num at zr
  have top:Complex.I∈D:=endpoints (by simp) (Or.inl (by simp))
  have bot: -Complex.I∈D:=endpoints (by simp) (Or.inr (by simp))
  have separate:¬JoinedIn D Complex.I (-Complex.I):=by
    rintro ⟨γ,image⟩
    let B:=fun v:unitInterval=>(γ v).re
    have ct:Continuous B:=continuous_re.comp γ.continuous
    obtain ⟨u,_,least⟩:=isCompact_univ.exists_isMinOn Set.univ_nonempty ct.continuousOn
    obtain ⟨v,_,great⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty ct.continuousOn
    have bl:-1<B u:=(image u).1.1
    have bh:B v<1:=(image v).1.2
    have l:Tendsto (fun t=>(F t).re) atBot (𝓝 (-1:ℝ)):=by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp lo
    have h:Tendsto (fun t=>(F t).re) atTop (𝓝 (1:ℝ)):=by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hi
    obtain ⟨a,ha⟩:=(l.eventually (gt_mem_nhds bl)).exists
    obtain ⟨b,hb⟩:=(h.eventually (lt_mem_nhds bh)).exists
    let t:=fun w:unitInterval=>a+(w:ℝ)*(b-a)
    have tt:Continuous t:=continuous_const.add (continuous_subtype_val.mul continuous_const)
    have t0:t 0=a:=by simp [t]
    have t1:t 1=b:=by simp [t]
    let E:=fun w:unitInterval×unitInterval=>F (t w.1)-γ w.2
    obtain ⟨w,zero⟩:=rectangle_intermediate_value_two_coordinates E
      ((cf.comp (tt.comp continuous_fst)).sub (γ.continuous.comp continuous_snd))
      (fun s=>by change (F (t 0)-γ s).re≤0;rw [t0,sub_re];exact sub_nonpos.mpr (ha.le.trans (least (mem_univ s))))
      (fun s=>by change 0≤(F (t 1)-γ s).re;rw [t1,sub_re];exact sub_nonneg.mpr ((great (mem_univ s)).trans hb.le))
      (fun s=>by change (F (t s)-γ 0).im<0;rw [γ.source,sub_im,I_im];exact sub_neg.mpr (mid _).2)
      (fun s=>by change 0<(F (t s)-γ 1).im;rw [γ.target,sub_im,neg_im,I_im];exact sub_pos.mpr (mid _).1)
    exact (image w.2).2 (subset_closure ⟨t w.1,sub_eq_zero.mp zero⟩)
  let U:=connectedComponentIn D Complex.I
  let V:=connectedComponentIn D (-Complex.I)
  refine ⟨U,(op.connectedComponentIn).mem_nhds (mem_connectedComponentIn top),
    V,(op.connectedComponentIn).mem_nhds (mem_connectedComponentIn bot),?_⟩
  intro K pre inH miss
  rintro ⟨x,xk,xu⟩ ⟨y,yk,yv⟩
  have sub:K⊆D:=by
    intro z zk
    refine ⟨inH _ zk,?_⟩
    intro zc
    rcases cl zc with real|eq|eq
    · exact Set.disjoint_left.mp miss zk real
    · have h:= (inH _ zk).1;subst z;norm_num at h
    · have h:= (inH _ zk).2
      have ze:z=(1:ℂ):=eq
      subst z;norm_num at h
  have yx:=pre.subset_connectedComponentIn xk sub yk
  have yu:y∈U:=by
    change y∈connectedComponentIn D Complex.I
    rw [connectedComponentIn_eq xu];exact yx
  have uv:U=V:=(connectedComponentIn_eq yu).trans (connectedComponentIn_eq yv).symm
  have inside: -Complex.I∈U:=uv ▸ mem_connectedComponentIn bot
  have pc:IsPathConnected U:=(op.connectedComponentIn).isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr top)
  exact separate ((pc.joinedIn _ (mem_connectedComponentIn top) _ inside).mono (connectedComponentIn_subset _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_ended_disk_arc_separates_opposite_vertical_windows
