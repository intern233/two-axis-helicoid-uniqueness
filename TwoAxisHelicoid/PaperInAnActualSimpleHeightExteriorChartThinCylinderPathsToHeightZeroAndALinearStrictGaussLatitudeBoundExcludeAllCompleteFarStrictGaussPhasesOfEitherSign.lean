import TwoAxisHelicoid.PaperTheTwoActualImaginaryTailsOfTheSimpleHeightCoordinatePreventAnyFarGaussPhaseFromContainingAGenuineConstantCylinderConnectionToPhysicalHeightZero
namespace TwoAxisHelicoid.Paper
open Set Complex Function Metric Filter Topology Bornology InnerProductSpace
noncomputable section

/-- All objects may be taken directly on the original material. A true path
on its own far cylinder is transported back through the inverse chart; the
two imaginary tails of that very chart then obstruct a whole remote phase. -/
theorem in_a_true_simple_height_exterior_chart_all_far_strict_gauss_phases_of_either_sign_are_excluded_by_thin_physical_cylinder_paths_to_height_zero
    {M : Type*} [TopologicalSpace M] (j : ℂ→M) (F P : M→ℂ) (h : M→ℝ)
    (X : ℂ→Fin 3→ℝ) (u : ℂ→ℝ) (c : ℝ)
    (geom : ∀ᶠ w in cobounded ℂ,
      (∀i,HarmonicAt (fun v=>X v i) w) ∧ ConformalCoordinateDerivatives X w ∧
      ((fun v=>X v 2)=ᶠ[𝓝 w] fun v=>v.re+(0:ℝ)) ∧
      F (j w)=w ∧ X w 2=h (j w) ∧ centralHorizontalSquare X w=‖P (j w)‖^2 ∧
      u w=Real.log ‖immersionGaussMap X w‖)
    (back : ∀T:ℝ,∃B:ℝ,∀p:M,B<‖P p‖→
      ContinuousAt F p ∧ (F p).re=h p ∧ j (F p)=p ∧ T<‖F p‖)
    (latitude : ∃d>0,∀ᶠ w in cobounded ℂ,u w=c→
      d*‖P (j w)‖≤|h (j w)| ∧ 0< |h (j w)|)
    (path : ∀ε>0,∃A:ℝ,∃η>0,∀p:M,A<‖P p‖→ |h p|≤η*‖P p‖→
        ∃q:M,h q=0 ∧ JoinedIn {v:M|‖P v‖=‖P p‖ ∧ |h v|<ε*‖P p‖} p q) :
    ∃T>0,∀U:Set ℂ,IsOpen U→(∀w∈closure U,T<‖w‖)→
      (∀w∈frontier U,u w=c)→(∀w∈U,c<u w)∨(∀w∈U,u w<c)→U=∅ := by
  obtain ⟨d,dp,lat⟩:=latitude
  obtain ⟨R,_,ready⟩:=hasBasis_cobounded_norm.mem_iff.mp (geom.and lat)
  let T:=max R 1+1
  have tp : 0<T := by dsimp only [T]; linarith [le_max_right R 1]
  have rt : R≤T := by dsimp only [T]; linarith [le_max_left R 1]
  have ot : 1≤T := by dsimp only [T]; linarith [le_max_right R 1]
  obtain ⟨B,inverse⟩:=back T
  obtain ⟨A,η,ep,paths⟩:=path d dp
  refine ⟨T,tp,?_⟩
  intro U op far edge sign
  by_contra ne
  have non := Set.nonempty_iff_ne_empty.mpr ne
  have gd (z : ℂ) (hz : z∈closure U) := (ready (rt.trans (far z hz).le)).1
  have hit : ∃w∈U,max A B<‖P (j w)‖ ∧ |X w 2|<η*‖P (j w)‖ := by
    rcases sign with plus|minus
    · apply every_remote_nonempty_strict_gauss_phase_with_its_true_constant_boundary_meets_every_far_physical_equatorial_cone
        (X:=X) (P:=P∘j) true op (fun w hw=>ot.trans (far w hw).le) non
        (fun w hw=>(gd w hw).1) (fun w hw=>(gd w hw).2.1) (fun w hw=>(gd w hw).2.2.1)
        (c:=c) _ _ (fun w hw=>(gd w (subset_closure hw)).2.2.2.2.2.1) _ ep
      · intro w hw;exact (gd w (subset_closure hw)).2.2.2.2.2.2 ▸ plus w hw
      · intro w hw;exact ((gd w hw.1).2.2.2.2.2.2.symm.trans (edge w hw)).le
    · apply every_remote_nonempty_strict_gauss_phase_with_its_true_constant_boundary_meets_every_far_physical_equatorial_cone
        (X:=X) (P:=P∘j) false op (fun w hw=>ot.trans (far w hw).le) non
        (fun w hw=>(gd w hw).1) (fun w hw=>(gd w hw).2.1) (fun w hw=>(gd w hw).2.2.1)
        (c:= -c) _ _ (fun w hw=>(gd w (subset_closure hw)).2.2.2.2.2.1) _ ep
      · intro w hw
        simp only [centralGaussSide, Bool.false_eq_true, ite_false,norm_inv,Real.log_inv,neg_lt_neg_iff]
        exact (gd w (subset_closure hw)).2.2.2.2.2.2 ▸ minus w hw
      · intro w hw
        simp only [centralGaussSide,Bool.false_eq_true,ite_false,norm_inv,Real.log_inv,neg_le_neg_iff]
        exact (edge w hw).symm.trans (gd w hw.1).2.2.2.2.2.2 |>.le
  obtain ⟨w,wu,radius,low⟩:=hit
  let p:=j w
  have pb : B<‖P p‖ := (le_max_right _ _).trans_lt radius
  have pa : A<‖P p‖ := (le_max_left _ _).trans_lt radius
  obtain ⟨q,qzero,γ,track⟩:=paths p pa (by change |h (j w)|≤_; rw [←(gd w (subset_closure wu)).2.2.2.2.1]; exact low.le)
  have rg(t:unitInterval) : ‖P (γ t)‖=‖P p‖ := (track t).1
  have ok(t:unitInterval) := inverse (γ t) ((rg t).symm ▸ pb)
  let K:=range (fun t:unitInterval=>F (γ t))
  have conn : IsPreconnected K := isPreconnected_range (continuous_iff_continuousAt.mpr fun t=>(ok t).1.comp γ.continuous.continuousAt)
  have wu' : w∈K := ⟨0,by change F (γ 0)=w; rw [γ.source];exact (gd w (subset_closure wu)).2.2.2.1⟩
  have off (z:ℂ) (large:T≤‖z‖) (re:z.re=0) (hbd:z∈frontier U):False:=by
    have a:=ready (rt.trans large)
    have vv: X z 2=z.re+0:=a.1.2.2.1.self_of_nhds
    have strict:0< |h (j z)|:=(a.2 (edge z hbd)).2
    rw [←a.1.2.2.2.2.1,vv,re,add_zero,abs_zero] at strict
    exact (lt_irrefl _ strict)
  have miss : ∀v∈K,v∉frontier U:=by
    rintro _ ⟨t,rfl⟩ hbd
    have a:=ready (rt.trans (ok t).2.2.2.le)
    have large: d*‖P (j (F (γ t)))‖≤|h (j (F (γ t)))|:=(a.2 (edge _ hbd)).1
    rw [(ok t).2.2.1,rg] at large
    exact (track t).2.not_ge large
  have fq:(F q).re=0:=by simpa only [γ.target,qzero] using (ok 1).2.1
  exact the_two_actual_imaginary_height_tails_exclude_every_far_open_phase_reached_by_a_true_constant_cylinder_connection_to_height_zero op tp
    (fun z hz=>far z (subset_closure hz)) off conn ⟨w,wu',wu⟩ miss (w:=F q) ⟨1,by change F (γ 1)=_;rw [γ.target]⟩ fq
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_a_true_simple_height_exterior_chart_all_far_strict_gauss_phases_of_either_sign_are_excluded_by_thin_physical_cylinder_paths_to_height_zero
