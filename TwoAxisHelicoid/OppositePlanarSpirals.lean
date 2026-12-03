module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace TwoAxisHelicoid
open Complex Set Filter Topology

/-- Invert a continuous strictly increasing radius on a ray. Clamping small
radii to the first point makes the resulting inverse a continuous real function. -/
theorem inverse_of_increasing_unbounded_radius {ρ : ℝ → ℝ} {a : ℝ}
    (c : ContinuousOn ρ (Ici a)) (mono : StrictMonoOn ρ (Ici a)) (escape : Tendsto ρ atTop atTop) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Tendsto g atTop atTop ∧ (∀ r, a≤g r) ∧
      ∀ r, ρ a≤r → ρ (g r)=r := by
  let f : Ici a → Ici (ρ a) := fun x => ⟨ρ x,mono.monotoneOn le_rfl x.2 x.2⟩
  have inc : StrictMono f := fun x y xy => mono x.2 y.2 xy
  have onto : Function.Surjective f := by
    intro r
    obtain ⟨x,mem,eq⟩ := intermediate_value_Ici c escape r.2
    exact ⟨⟨x,mem⟩,Subtype.ext eq⟩
  let e := StrictMono.orderIsoOfSurjective f inc onto
  let clamp (r : ℝ) : Ici (ρ a) := ⟨max (ρ a) r,le_max_left _ _⟩
  let g (r : ℝ) := (e.symm (clamp r)).1
  have cont : Continuous clamp := (continuous_const.max continuous_id).subtype_mk _
  have left (r : ℝ) : a≤g r := (e.symm (clamp r)).2
  have right (r : ℝ) (h : ρ a≤r) : ρ (g r)=r := by
    have eq := congrArg Subtype.val (e.apply_symm_apply (clamp r))
    exact eq.trans (max_eq_right h)
  refine ⟨g,continuous_subtype_val.comp (e.symm.continuous.comp cont),?_,left,right⟩
  apply Filter.tendsto_atTop.mpr
  intro b
  let d := max a b
  have ad : a≤d := le_max_left _ _
  have fd : ρ a≤ρ d := mono.monotoneOn le_rfl ad ad
  filter_upwards [eventually_ge_atTop (ρ d)] with r hr
  apply (le_max_right a b).trans
  exact (mono.le_iff_le ad (left r)).mp (by rw [right r (fd.trans hr)]; exact hr)

/-- Two escaping planar rays whose continuously lifted angles go to opposite
infinities meet outside every pair of initial time intervals, provided that
one radius is eventually strictly increasing. The second radius can fluctuate. -/
theorem oppositely_winding_rays_meet {W V : ℝ → ℂ} {θ φ : ℝ → ℝ}
    (data : ∀ᶠ t in atTop, ContinuousAt W t ∧ ContinuousAt V t ∧ ContinuousAt θ t ∧ ContinuousAt φ t ∧
      W t=‖W t‖*exp ((θ t:ℂ)*I) ∧ V t=‖V t‖*exp ((φ t:ℂ)*I))
    (wm : ∃ b : ℝ, StrictMonoOn (fun t => ‖W t‖) (Ici b))
    (gw : Tendsto (fun t => ‖W t‖) atTop atTop) (gv : Tendsto (fun t => ‖V t‖) atTop atTop)
    (up : Tendsto θ atTop atTop) (down : Tendsto φ atTop atBot) :
    ∀ cutoff : ℝ, ∃ t≥cutoff, ∃ u≥cutoff, W t=V u := by
  intro cutoff
  obtain ⟨first,strict⟩ := wm
  obtain ⟨a,tail⟩ := eventually_atTop.mp (data.and ((eventually_ge_atTop first).and (eventually_ge_atTop cutoff)))
  have fa := (tail a le_rfl).2.1
  have ca := (tail a le_rfl).2.2
  let ρ := fun t => ‖W t‖
  have rad : ContinuousOn ρ (Ici a) := fun t ht => (tail t ht).1.1.norm.continuousWithinAt
  obtain ⟨g,cg,lg,start,inv⟩ := inverse_of_increasing_unbounded_radius rad (strict.mono (Ici_subset_Ici.mpr fa)) gw
  let h (u : ℝ) := g ‖V u‖
  let Δ (u : ℝ) := θ (h u)-φ u
  have lim : Tendsto Δ atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [(up.comp (lg.comp gv)).eventually_ge_atTop b,down.eventually_le_atBot 0] with u large small
    change b≤θ (h u) at large
    change b≤θ (h u)-φ u
    linarith
  obtain ⟨b,far⟩ := eventually_atTop.mp ((eventually_ge_atTop a).and (gv.eventually_ge_atTop (ρ a)))
  have smooth : ContinuousOn Δ (Ici b) := by
    intro u hu
    have pu := (tail u (far u hu).1).1
    have pt := (tail (h u) (start _)).1
    exact ((pt.2.2.1.comp (cg.continuousAt.comp pu.2.1.norm)).sub pu.2.2.2.1).continuousWithinAt
  have pp : (0:ℝ)<2*Real.pi := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (Δ b/(2*Real.pi))
  have contains : Δ b≤(n:ℝ)*(2*Real.pi) := ((div_lt_iff₀ pp).mp hn).le
  obtain ⟨u,hu,hit⟩ := intermediate_value_Ici smooth lim contains
  refine ⟨h u,ca.trans (start _),u,ca.trans (far u hu).1,?_⟩
  have equal : θ (h u)=(n:ℝ)*(2*Real.pi)+φ u := sub_eq_iff_eq_add.mp hit
  have phase : exp ((θ (h u):ℂ)*I)=exp ((φ u:ℂ)*I) := by
    rw [equal]
    push_cast
    rw [add_mul,exp_add,show (n:ℂ)*(2*(Real.pi:ℂ))*I=n*(2*(Real.pi:ℂ)*I) by ring,
      exp_nat_mul_two_pi_mul_I,one_mul]
  have normeq : ‖W (h u)‖=‖V u‖ := inv _ (far u hu).2
  calc
    W (h u) = ‖W (h u)‖*exp ((θ (h u):ℂ)*I) := (tail _ (start _)).1.2.2.2.2.1
    _ = ‖V u‖*exp ((φ u:ℂ)*I) := by rw [normeq,phase]
    _ = V u := (tail _ (far u hu).1).1.2.2.2.2.2.symm
end TwoAxisHelicoid
