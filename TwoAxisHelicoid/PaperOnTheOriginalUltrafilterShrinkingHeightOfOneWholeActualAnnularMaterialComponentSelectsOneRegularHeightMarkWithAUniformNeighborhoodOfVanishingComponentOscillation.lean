import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The selected centers stay away from the original concentration.
All height estimates on their whole connected components hold on the
original ultrafilter for this single choice of centers. -/
theorem arbitrarily_small_height_on_whole_fixed_radius_material_components_of_a_uniform_annulus_selects_one_marked_limit_of_the_exact_prescribed_height
    {M:Type*}[TopologicalSpace M](base:M)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    (Z:ℕ→M→E3)(x n:E3){r:ℝ}(rp:0<r)
    (tests:∀ε>0,ε≤1 → ∀ᶠ i in (l:Filter ℕ),∃p:M,1/2≤dist (Z i p) x ∧ dist (Z i p) x≤3 ∧
      ∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i p) r) p,|inner ℝ (Z i q-x) n|<ε):
    ∃(p:ℕ→M)(y:E3),1/2≤dist y x ∧ dist y x≤3 ∧ inner ℝ (y-x) n=0 ∧
      Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 y) ∧
      ∀ε>0,∀ᶠ i in (l:Filter ℕ),∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (p i)) r) (p i),|inner ℝ (Z i q-x) n|<ε := by
  classical
  let h:=fun k:ℕ=>(k:ℝ)+1
  let P:=fun (k i:ℕ)(p:M)=>1/2≤dist (Z i p) x ∧ dist (Z i p) x≤3 ∧
    ∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i p) r) p,|inner ℝ (Z i q-x) n|<1/h k
  have h1(k:ℕ):1≤h k:=by dsimp [h];linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have each(k:ℕ):∀ᶠ i in (l:Filter ℕ),∃p,P k i p:=tests _ (one_div_pos.mpr (zero_lt_one.trans_le (h1 k))) (by simpa only [one_mul] using (div_le_iff₀ (zero_lt_one.trans_le (h1 k))).mpr (by simpa only [one_mul] using h1 k))
  obtain ⟨j,jg,yes⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃p,P k i p) each
  let p:=fun i=>if hi:∃p,P (j i) i p then hi.choose else base
  have ok:∀ᶠ i in (l:Filter ℕ),P (j i) i (p i):=yes.mono (fun i ex=>by dsimp only [p];rw [dite_eq_left ex];exact ex.choose_spec)
  have grow:Tendsto (fun i=>h (j i)) (l:Filter ℕ) atTop:=tendsto_atTop_mono (fun i=>(show (j i:ℝ)≤h (j i) by dsimp [h];linarith)) (tendsto_natCast_atTop_atTop.comp jg)
  have zero:Tendsto (fun i=>1/h (j i)) (l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop grow
  have bounded:closedBall x 3∈l.map (fun i=>Z i (p i)):=ok.mono (fun i f=>mem_closedBall.mpr f.2.1)
  obtain ⟨y,ym,cv⟩:=(isCompact_closedBall x 3).ultrafilter_le_nhds' (l.map (fun i=>Z i (p i))) bounded
  have lim:Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 y):=cv
  have cb:∀ε>0,∀ᶠ i in (l:Filter ℕ),∀q∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (p i)) r) (p i),|inner ℝ (Z i q-x) n|<ε:=by
    intro ε ep
    filter_upwards [ok,zero.eventually_lt_const ep] with i f sm q qm
    exact (f.2.2 q qm).trans sm
  refine ⟨p,y,ge_of_tendsto (lim.dist tendsto_const_nhds) (ok.mono fun i f=>f.1),mem_closedBall.mp ym,?_,lim,cb⟩
  have prod:Tendsto (fun i=>inner ℝ (Z i (p i)-x) n) (l:Filter ℕ) (𝓝 (inner ℝ (y-x) n)):=(lim.sub tendsto_const_nhds).inner tendsto_const_nhds
  apply tendsto_nhds_unique prod
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [cb ε ep] with i f
  rw [dist_zero_right,Real.norm_eq_abs]
  exact f (p i) (mem_connectedComponentIn (show p i∈(Z i) ⁻¹' ball (Z i (p i)) r from mem_ball_self rp))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_small_height_on_whole_fixed_radius_material_components_of_a_uniform_annulus_selects_one_marked_limit_of_the_exact_prescribed_height
