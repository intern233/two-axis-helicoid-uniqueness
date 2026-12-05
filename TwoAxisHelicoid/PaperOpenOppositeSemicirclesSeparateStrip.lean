import TwoAxisHelicoid.PaperProperStripArcSeparatesVerticalWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Filter Metric
open scoped unitInterval Topology
private theorem horizontal_strip_boundary_can_reach_pole (w:ℂ)(one:‖w‖=1)
    (positive:0<w.im):
    JoinedIn {z:ℂ | -1<z.re ∧ z.re<1 ∧ 1≤‖z‖} w Complex.I:=by
  have sq:w.re^2+w.im^2=1:=by nlinarith [show ‖w‖^2=w.re^2+w.im^2 from by rw [Complex.sq_norm,Complex.normSq_apply]; ring]
  have rr:w.re^2<1:=by nlinarith [sq, sq_pos_of_pos positive]
  have lo: -1<w.re:=by nlinarith [sq_nonneg (w.re+1)]
  have hi: w.re<1:=by nlinarith [sq_nonneg (w.re-1)]
  have im1:w.im≤1:=(le_abs_self w.im).trans (w.abs_im_le_norm.trans_eq one)
  let v:ℂ:=⟨w.re,1⟩
  have vpath:JoinedIn {z:ℂ | -1<z.re ∧ z.re<1 ∧ 1≤‖z‖} w v:=by
    refine ⟨Path.segment w v,?_⟩
    intro t
    change (-1:ℝ)<_ ∧ _<1 ∧ 1≤_
    let x:=Path.segment w v t
    have coord:x=(1-(t:ℝ)) • w+(t:ℝ) • v:=by simp only [x,Path.segment_apply,AffineMap.lineMap_apply_module]
    have re:x.re=w.re:=by rw [coord];simp [v];ring
    have im:w.im≤x.im:=by rw [coord];simp [v];nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr im1)]
    have gr:w.re^2+w.im^2≤x.re^2+x.im^2:=by rw [re];nlinarith [mul_nonneg (sub_nonneg.mpr im) (by linarith : 0≤x.im+w.im)]
    have q:1≤‖x‖:=by
      have se:‖x‖^2=x.re^2+x.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply]; ring
      nlinarith [sq,se,gr,norm_nonneg x]
    exact ⟨re ▸ lo,re ▸ hi,q⟩
  have hpath:JoinedIn {z:ℂ | -1<z.re ∧ z.re<1 ∧ 1≤‖z‖} v Complex.I:=by
    refine ⟨Path.segment v Complex.I,?_⟩
    intro t
    let x:=Path.segment v Complex.I t
    have coord:x=(1-(t:ℝ)) • v+(t:ℝ) • Complex.I:=by simp only [x,Path.segment_apply,AffineMap.lineMap_apply_module]
    have re:x.re=(1-(t:ℝ))*w.re:=by rw [coord];simp [v]
    have im:x.im=1:=by rw [coord];simp [v]
    have bd:|x.re|<1:=by
      rw [re,abs_mul,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      have h:=mul_le_mul_of_nonneg_right (by linarith [t.property.1] : 1-(t:ℝ)≤1) (abs_nonneg w.re)
      exact h.trans_lt (by simpa only [one_mul] using abs_lt.mpr ⟨lo,hi⟩)
    have les:1≤‖x‖:=by simpa only [im,abs_one] using x.abs_im_le_norm
    exact ⟨(abs_lt.mp bd).1,(abs_lt.mp bd).2,les⟩
  exact vpath.trans hpath
/-- An embedded sheet of the terminal collar cut by an axis cannot reach
any two prescribed points of opposite open boundary semicircles. -/
theorem disk_arc_separates_any_two_opposite_semicircle_windows
    (F:ℝ→ℂ)(cf:Continuous F)(lo:Tendsto F atBot (𝓝 (-1)))(hi:Tendsto F atTop (𝓝 1))
    (ins:∀t,‖F t‖<1) (u v:ℂ)(un:‖u‖=1)(vn:‖v‖=1)(up:0<u.im)(vm:v.im<0):
    ∃U∈𝓝 u,∃V∈𝓝 v,∀K:Set ℂ,IsPreconnected K→(∀z∈K,-1<z.re ∧ z.re<1)→Disjoint K (range F)→
      (K∩U).Nonempty→¬(K∩V).Nonempty:=by
  let D:={z:ℂ | -1<z.re ∧ z.re<1} ∩ (closure (range F))ᶜ
  have op:IsOpen D:=((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).inter isClosed_closure.isOpen_compl
  have cl:=closure_range_real_curve_with_two_limits F cf lo hi
  have inside:{z:ℂ | -1<z.re ∧ z.re<1 ∧ 1≤‖z‖}⊆D:=by
    intro z h;refine ⟨⟨h.1,h.2.1⟩,?_⟩
    intro invalid;rcases cl invalid with ⟨t,rfl⟩|rfl|eq
    · exact (ins t).not_ge h.2.2
    · have imp:=h.1;norm_num at imp
    · change z=(1:ℂ) at eq;rw [eq] at h;have imp:=h.2.1;norm_num at imp
  have top:JoinedIn D u Complex.I:=(horizontal_strip_boundary_can_reach_pole u un up).mono inside
  have bot:JoinedIn D v (-Complex.I):=by
    obtain ⟨P,path⟩:=horizontal_strip_boundary_can_reach_pole (-v) (by simpa using vn) (by simpa using vm)
    have np:∀t:unitInterval, -P t∈D:=by
      intro t;apply inside;obtain ⟨a,b,c⟩:=path t
      exact ⟨by simpa using neg_lt_neg b,by simpa using neg_lt_neg a,by simpa using c⟩
    exact ⟨⟨⟨fun t=> -P t,P.continuous.neg⟩,by simp,by simp⟩,np⟩
  obtain ⟨U,nu,V,nv,sep⟩:=two_ended_disk_arc_separates_opposite_vertical_windows F cf lo hi
    (fun t=>abs_lt.mp ((F t).abs_im_le_norm.trans_lt (ins t)))
  let CU:=connectedComponentIn D u
  let CV:=connectedComponentIn D v
  refine ⟨CU,(op.connectedComponentIn).mem_nhds (mem_connectedComponentIn top.source_mem),
    CV,(op.connectedComponentIn).mem_nhds (mem_connectedComponentIn bot.source_mem),?_⟩
  intro K pre hor apart
  rintro ⟨x,xk,xu⟩ ⟨y,yk,yv⟩
  have Kd:K⊆D:=by
    intro z zk;refine ⟨hor z zk,?_⟩
    intro hc;rcases cl hc with real|rfl|eq
    · exact disjoint_left.mp apart zk real
    · have bad:=(hor _ zk).1;norm_num at bad
    · change z=(1:ℂ) at eq;rw [eq] at zk;have bad:=(hor _ zk).2;norm_num at bad
  have same:CU=CV:=by
    have h:=pre.subset_connectedComponentIn xk Kd yk
    have yy:y∈CU:=by rw [show CU=connectedComponentIn D x from connectedComponentIn_eq xu];exact h
    exact (connectedComponentIn_eq yy).trans (connectedComponentIn_eq yv).symm
  have sub:CU⊆D:=connectedComponentIn_subset _ _
  have tu:Complex.I∈CU:=((isPathConnected_pathComponentIn top.source_mem).isConnected.isPreconnected.subset_connectedComponentIn (JoinedIn.refl top.source_mem) pathComponentIn_subset) top
  have tv:-Complex.I∈CU:=same ▸ ((isPathConnected_pathComponentIn bot.source_mem).isConnected.isPreconnected.subset_connectedComponentIn (JoinedIn.refl bot.source_mem) pathComponentIn_subset) bot
  exact sep CU isPreconnected_connectedComponentIn (fun z hz=>(sub hz).1)
    (disjoint_left.mpr fun z hz zF=>(sub hz).2 (subset_closure zF))
    ⟨Complex.I,tu,mem_of_mem_nhds nu⟩ ⟨-Complex.I,tv,mem_of_mem_nhds nv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disk_arc_separates_any_two_opposite_semicircle_windows
