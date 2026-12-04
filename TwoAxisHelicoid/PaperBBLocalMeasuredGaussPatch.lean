import TwoAxisHelicoid.PaperClosedRoundHeightTail
import Mathlib.Analysis.Complex.Convex
import TwoAxisHelicoid.OneEndedPlaneLogarithm

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- Two continuous logarithms on one open half-plane differ by a
constant. No analytic continuation across the thick annulus is needed. -/
theorem log_on_halfplane_is_translation {u : ℂ→ℂ} {k : ℂ} {T : ℝ}
    (cu : ContinuousOn u {z : ℂ | T<z.re})
    (eq : ∀ z : ℂ,T<z.re → exp (u z)=exp (z+k)) :
    ∃ d : ℂ,∀ z : ℂ,T<z.re → u z=z+d := by
  let U := {z : ℂ | T<z.re}
  let z₀ : U := ⟨((T+1:ℝ):ℂ),by change T<T+1; linarith⟩
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (convex_halfSpace_re_gt T).isPreconnected
  let E := {z : ℂ // z≠0}
  let π (z : ℂ) : E := ⟨exp z,exp_ne_zero _⟩
  have cover : IsCoveringMap π := Complex.isCoveringMap_exp
  let d := u z₀-z₀.val
  have dk : exp d=exp k := by
    rw [show exp d=exp (u z₀)/exp z₀.val by exact exp_sub _ _,eq _ z₀.property,exp_add]
    field_simp
  have same : U.domRestrict u = (fun z : U => z.val+d) := by
    refine cover.eq_of_comp_eq (continuousOn_iff_continuous_domRestrict.mp cu) (continuous_subtype_val.add continuous_const) ?_ z₀ ?_
    · funext z
      apply Subtype.ext
      change exp (u z.val)=exp (z.val+d)
      rw [eq z.val z.property,exp_add,exp_add,dk]
    · change u z₀=z₀.val+d
      dsimp [d]; abel
  exact ⟨d,fun z h=>congrFun same ⟨z,h⟩⟩

private theorem large_gauss_only_near_puncture {ρ : ℝ} {g : ℂ→ℂ}
    (cg : ContinuousOn g {z : ℂ | 0<‖z‖ ∧ ‖z‖≤ρ}) {δ : ℝ} (dp : 0<δ) :
    ∃ D : ℝ,∀ x : BBClosedRoundTail 0 ρ,D<‖g x.val‖ → ‖x.val‖<δ := by
  let S := closedBall (0:ℂ) ρ ∩ {z : ℂ | δ≤‖z‖}
  have cs : IsCompact S := (isCompact_closedBall (0:ℂ) ρ).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨D,bd⟩ := cs.exists_bound_of_continuousOn (cg.mono (show S⊆{z : ℂ | 0<‖z‖ ∧ ‖z‖≤ρ} from
    fun z hz=>⟨dp.trans_le hz.2,by simpa [mem_closedBall,dist_zero_right] using hz.1⟩))
  refine ⟨D,?_⟩
  intro x big
  by_contra! fail
  exact big.not_ge (bd x.val ⟨(by simpa [mem_closedBall,dist_zero_right] using x.property.2),fail⟩)

/-- A parametrization of the high-|g| region by a single local
logarithm forces a previously constructed punctured logarithm F to be
univalent over a high half-plane, even if F was only obtained after
the conformal compactification. -/
theorem punctured_log_data_of_coercive_measured_gauss_halfplane {ρ δ k : ℝ} (dp : 0<δ)
    {F g : ℂ→ℂ}
    (logg : ∀ z : ℂ,0<‖z‖ → ‖z‖<δ → ContinuousAt F z ∧ g z=exp (F z))
    (p : ℂ→BBClosedRoundTail 0 ρ) (cp : ContinuousOn p {z : ℂ | 0≤z.re})
    (closeP : ∀ s : ℝ, 0<s → ∃ D : ℝ,∀ z : ℂ,0≤z.re → D<z.re → ‖(p z).val‖<s)
    (val : ∀ z : ℂ,0≤z.re → g (p z).val=exp (z+(k:ℂ)))
    (onto : ∀ x : BBClosedRoundTail 0 ρ,Real.exp k≤‖g x.val‖ → ∃ z : ℂ,0≤z.re ∧ p z=x) :
    (∀ A : ℝ,∃ᶠ z in 𝓝[≠] (0:ℂ), A<(F z).re) ∧
      ∃ B : ℝ, InjOn F {z : ℂ | 0<‖z‖ ∧ ‖z‖<min δ ρ ∧ B<(F z).re} := by
  obtain ⟨D,small⟩ := closeP δ dp
  let T := max 1 D
  have tp : 0<T := zero_lt_one.trans_le (le_max_left _ _)
  have phys (z : ℂ) (hz : T<z.re) : ‖(p z).val‖<δ := by
    exact small z (tp.trans hz).le ((le_max_right 1 D).trans_lt hz)
  let u (z : ℂ) := F (p z).val
  have cu : ContinuousOn u {z : ℂ | T<z.re} := by
    intro z hz
    have pc : ContinuousOn (fun w : ℂ => (p w).val) {v : ℂ | T<v.re} :=
      continuous_subtype_val.comp_continuousOn (cp.mono (fun w hw=>(tp.trans (show T<w.re from hw)).le))
    exact (logg _ (p z).property.1 (phys z hz)).1.comp_continuousWithinAt (f:=fun w : ℂ => (p w).val) (pc z hz)
  obtain ⟨d,shift⟩ := log_on_halfplane_is_translation cu (k:=(k:ℂ))
    (fun z hz=>((logg _ (p z).property.1 (phys z hz)).2).symm.trans (val z (tp.trans hz).le))
  constructor
  · intro A
    by_contra no
    have ev : ∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re≤A := by simpa only [not_frequently,not_lt] using no
    obtain ⟨s,sp,near⟩ := Metric.mem_nhdsWithin_iff.mp ev
    obtain ⟨Q,close⟩ := closeP s sp
    let t := max T (max (A-d.re) Q)+1
    have large : T<t := by dsimp [t]; linarith [le_max_left T (max (A-d.re) Q)]
    have tt : max (A-d.re) Q<t := by dsimp [t]; linarith [le_max_right T (max (A-d.re) Q)]
    have norm : ‖(p (t:ℂ)).val‖<s := by
      apply close (t:ℂ) (tp.trans large).le
      exact (le_max_right (A-d.re) Q).trans_lt tt
    have h := near (show (p (t:ℂ)).val∈ball (0:ℂ) s ∩ {0}ᶜ from ⟨by simpa [mem_ball,dist_zero_right] using norm,
      norm_pos_iff.mp (p (t:ℂ)).property.1⟩)
    have sh := congrArg Complex.re (shift (t:ℂ) large)
    change (F (p (t:ℂ)).val).re=t+d.re at sh
    change (F (p (t:ℂ)).val).re≤A at h
    linarith [le_max_left (A-d.re) Q]
  · refine ⟨T+k,?_⟩
    have repr {x : ℂ} (hx : 0<‖x‖ ∧ ‖x‖<min δ ρ ∧ T+k<(F x).re) :
        ∃ z : ℂ,T<z.re ∧ (p z).val=x ∧ F x=z+d := by
      let q : BBClosedRoundTail 0 ρ := ⟨x,hx.1,(hx.2.1.trans_le (min_le_right _ _)).le⟩
      have lg := (logg x hx.1 (hx.2.1.trans_le (min_le_left _ _))).2
      have bd : Real.exp k≤‖g q.val‖ := by
        change Real.exp k≤‖g x‖
        rw [lg,norm_exp]
        exact Real.exp_le_exp.mpr (by linarith [hx.2.2])
      obtain ⟨z,hz,pq⟩ := onto q bd
      have matchG := (val z hz).symm.trans (by rw [pq])
      have re := congrArg norm (matchG.trans lg)
      simp only [norm_exp,add_re,ofReal_re] at re
      have re := Real.exp_injective re
      have hi : T<z.re := by linarith [hx.2.2]
      have px : (p z).val=x := congrArg Subtype.val pq
      have sh := shift z hi
      change F (p z).val=z+d at sh
      exact ⟨z,hi,px,px ▸ sh⟩
    intro x hx y hy eq
    obtain ⟨s,_,pS,fS⟩ := repr hx
    obtain ⟨t,_,pT,fT⟩ := repr hy
    have st : s=t := add_right_cancel (fS.symm.trans (eq.trans fT))
    exact pS.symm.trans (st ▸ pT)

theorem punctured_log_data_of_local_gauss_halfplane {ρ δ k : ℝ} (dp : 0<δ)
    {F g : ℂ→ℂ} (cg : ContinuousOn g {z : ℂ | 0<‖z‖ ∧ ‖z‖≤ρ})
    (logg : ∀ z : ℂ,0<‖z‖ → ‖z‖<δ → ContinuousAt F z ∧ g z=exp (F z))
    (p : ℂ→BBClosedRoundTail 0 ρ) (cp : ContinuousOn p {z : ℂ | 0≤z.re})
    (val : ∀ z : ℂ,0≤z.re → g (p z).val=exp (z+(k:ℂ)))
    (onto : ∀ x : BBClosedRoundTail 0 ρ,Real.exp k≤‖g x.val‖ → ∃ z : ℂ,0≤z.re ∧ p z=x) :
    (∀ A : ℝ,∃ᶠ z in 𝓝[≠] (0:ℂ), A<(F z).re) ∧
      ∃ B : ℝ, InjOn F {z : ℂ | 0<‖z‖ ∧ ‖z‖<min δ ρ ∧ B<(F z).re} := by
  apply punctured_log_data_of_coercive_measured_gauss_halfplane dp logg p cp _ val onto
  intro s sp
  obtain ⟨D,small⟩ := large_gauss_only_near_puncture cg sp
  refine ⟨D-k+1,?_⟩
  intro z hz big
  apply small
  rw [val z hz,norm_exp,add_re,ofReal_re]
  linarith [Real.add_one_le_exp (z.re+k)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.log_on_halfplane_is_translation
#print axioms TwoAxisHelicoid.Paper.punctured_log_data_of_local_gauss_halfplane
