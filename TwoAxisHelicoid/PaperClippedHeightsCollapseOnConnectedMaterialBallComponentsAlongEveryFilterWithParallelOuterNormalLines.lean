import TwoAxisHelicoid.PaperAllBoundedAmbientComponentsHaveConstantOuterClippedHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The bounded-ball component estimate holds on the same observation filter as the
outer normal control. No convergence properties are required of the positive scales. -/
theorem outer_gauss_collapses_clipped_heights_of_original_ball_components_along_the_given_filter
    {ι:Type*}(f:Filter ι)(s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ι→ℝ)(ap:∀i,0<a i){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀B η:ℝ,0<B→0<η→∀ᶠ i in f,∀q:s.carrier,‖a i • X q‖≤B→1≤ inner ℝ (a i • X q) n→
       ‖N (X q)-n‖<η ∨ ‖N (X q)+n‖<η)→
    ∀A ε:ℝ,0<ε→∀ᶠ i in f,∀p q:s.carrier,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
        |max (inner ℝ (Y q) n) 1-max (inner ℝ (Y p) n) 1|<ε:=by
  intro X outer A ε ep
  let Q:=fun i=>∀p q:s.carrier,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
        |max (inner ℝ (Y q) n) 1-max (inner ℝ (Y p) n) 1|<ε
  change ∀ᶠ i in f,Q i
  by_contra absent
  have bad:∃ᶠ i in f,¬Q i:=by simpa only [Filter.Frequently,not_not] using absent
  let t:=fun j:ℕ=>(j:ℝ)+1
  have tp(j):0<t j:=by dsimp [t];positivity
  have row(j:ℕ):∃i:ι,¬Q i ∧ ∀q:s.carrier,‖a i • X q‖≤t j→1≤ inner ℝ (a i • X q) n→
      ‖N (X q)-n‖<1/t j ∨ ‖N (X q)+n‖<1/t j:=
    (bad.and_eventually (outer _ _ (tp j) (one_div_pos.mpr (tp j)))).exists
  choose k fail ctrl using row
  have grow:Tendsto t atTop atTop:=tendsto_atTop_mono (f:=fun j:ℕ=>(j:ℝ))
    (fun _=>by dsimp [t];linarith) tendsto_natCast_atTop_atTop
  have small:Tendsto (fun j=>1/t j) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have applies:=outer_gauss_collapses_clipped_height_on_all_ambient_ball_components s normal (a ∘ k)
    (fun i=>ap _) unit (by
      intro K ck upper η pos
      obtain ⟨b,cap⟩:=ck.isBounded.exists_norm_le
      filter_upwards [grow.eventually (eventually_ge_atTop b),small.eventually_lt_const pos] with j large tiny q hq
      exact (ctrl j q ((cap _ hq).trans large) (upper _ hq)).imp (fun v=>v.trans tiny) (fun v=>v.trans tiny)) A ε ep
  obtain ⟨j,ok⟩:=applies.exists
  exact fail j ok
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.outer_gauss_collapses_clipped_heights_of_original_ball_components_along_the_given_filter
