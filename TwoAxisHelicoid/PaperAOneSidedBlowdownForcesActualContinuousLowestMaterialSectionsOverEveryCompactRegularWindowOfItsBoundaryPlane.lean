import TwoAxisHelicoid.PaperUniformTrueFiberSamplesAndExclusionBelowAnyCompactRegularCentralWindowOfAOneSidedUnmarkedBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
set_option maxHeartbeats 1400000
theorem a_one_sided_raw_end_limit_has_arbitrarily_shallow_genuine_continuous_lowest_material_sections_over_every_compact_regular_piece_of_its_central_plane
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)
    (side:∀x∈D.L,0 ≤ inner ℝ x n){K:Set E3}(comp:IsCompact K)(free:∀w∈K,inner ℝ w n=0 ∧ w∉D.P):
    let Z:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃G:C(K,s.carrier),∀w:K,∃b:ℝ,|b|<ε ∧ Z i (G w)=(w:E3)+b • n:=by
  classical
  intro Z
  let _ : CompactSpace K:=isCompact_iff_compactSpace.mp comp
  let S(i:ℕ):Set (K×ℝ):=(fun z:K×ℝ=>(z.1:E3)+z.2 • n) ⁻¹' range (Z i)
  have embed(i:ℕ):Topology.IsClosedEmbedding (Z i):=
    (Homeomorph.smulOfNeZero (a i) (D.atlas.positive i).ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have closed(i:ℕ):IsClosed (S i):=(embed i).isClosed_range.preimage ((continuous_subtype_val.comp continuous_fst).add (continuous_snd.smul continuous_const))
  let B(i:ℕ)(w:K):Set ℝ:=Icc (-1:ℝ) 1 ∩ (fun b:ℝ=>(w,b)) ⁻¹' (S i)
  let f(i:ℕ)(w:K):=sInf (B i w)
  let good(i:ℕ):=∀w:K,f i w∈Icc (-1:ℝ) 1 ∧ (w,f i w)∈S i ∧ ∀b∈Icc (-1:ℝ) 1,(w,b)∈S i→f i w≤b
  have mins:∀ᶠ i in (D.l:Filter ℕ),good i:=by
    filter_upwards [D.every_compact_regular_base_piece_has_uniform_actual_normal_fiber_samples_at_arbitrarily_small_height flat comp free (ε:=1) zero_lt_one] with i near
    intro w
    obtain ⟨b,low,actual⟩:=near w w.property
    have mem:b∈B i w:=⟨⟨(abs_lt.mp low).1.le,(abs_lt.mp low).2.le⟩,actual⟩
    have bd:BddBelow (B i w):=⟨-1,fun _ h=>h.1.1⟩
    have cl:IsClosed (B i w):=isClosed_Icc.inter ((closed i).preimage (continuous_const.prodMk continuous_id))
    have best:f i w∈B i w:=cl.csInf_mem ⟨b,mem⟩ bd
    exact ⟨best.1,best.2,fun v hv vs=>csInf_le bd (show v∈B i w from ⟨hv,vs⟩)⟩
  have shrink(ε:ℝ)(ep:0<ε):∀ᶠ i in (D.l:Filter ℕ),∀w:K,|f i w|<ε:=by
    let d:=min ε 1
    have dp:0<d:=lt_min ep zero_lt_one
    filter_upwards [mins,D.every_compact_regular_base_piece_has_uniform_actual_normal_fiber_samples_at_arbitrarily_small_height flat comp free dp,
      D.a_compact_window_below_a_one_sided_plane_of_the_true_support_eventually_contains_no_original_material flat.1 side comp (fun w hw=>(free w hw).1) dp] with i best near avoid w
    obtain ⟨b,low,hit⟩:=near w w.property
    have bl:|b|<1:=low.trans_le (min_le_right _ _)
    have upper:= (best w).2.2 b ⟨(abs_lt.mp bl).1.le,(abs_lt.mp bl).2.le⟩ hit
    apply abs_lt.mpr
    constructor
    · by_contra! small
      have bad:=avoid w w.property (f i w) ⟨(best w).1.1,small.trans (neg_le_neg (min_le_left ε 1))⟩
      exact bad (best w).2.1
    · exact upper.trans_lt ((abs_lt.mp low).2.trans_le (min_le_left _ _))
  let pred:=fun i (w:E3)=>∀hw:w∈K,ContinuousAt (f i) ⟨w,hw⟩
  obtain ⟨O,_,inside,cont⟩:=compact_eventual_physical_neighborhood comp pred (by
    intro x xk
    obtain ⟨r,rp,win⟩:=D.regular_plane_windows_carry_through_seed_local_sections_on_every_compact_base_piece flat comp free x xk
    obtain ⟨d,dp,charts⟩:=win 1 zero_lt_one
    refine ⟨r,rp,?_⟩
    filter_upwards [mins,shrink d dp,charts] with i best low charts w close wk
    let v:K:=⟨w,wk⟩
    obtain ⟨u,cu,start,law⟩:=charts w ⟨wk,ball_subset_closedBall close⟩ (f i v) (low v) (best v).2.1
    let V:Set K:=Subtype.val ⁻¹' ball x r
    have op:IsOpen V:=isOpen_ball.preimage continuous_subtype_val
    have near:V∈𝓝 v:=op.mem_nhds close
    have dom:MapsTo (Subtype.val:K→E3) V (K∩closedBall x r):=fun j hj=>⟨j.property,ball_subset_closedBall hj⟩
    have curr:ContinuousAt (u ∘ (Subtype.val:K→E3)) v:=(cu.comp continuous_subtype_val.continuousOn dom).continuousAt near
    apply a_minimizing_fiber_height_is_continuous_at_each_mark_where_it_has_a_continuous_local_majorant (closed i) (f i) best v _ curr start
    filter_upwards [near] with y yv
    have ok:=law y (dom yv)
    exact (best y).2.2 _ ⟨(abs_lt.mp ok.1).1.le,(abs_lt.mp ok.1).2.le⟩ ok.2)
  intro ε ep
  filter_upwards [mins,shrink ε ep,cont] with i best small localCont
  have cf:Continuous (f i):=continuous_iff_continuousAt.mpr (fun w=>localCont w (inside w.property) w.property)
  choose q hq using fun w:K=>show (w:E3)+f i w • n∈range (Z i) from (best w).2.1
  have cq:Continuous q:=(embed i).isEmbedding.continuous_iff.mpr ((continuous_subtype_val.add (cf.smul continuous_const)).congr (fun w=>(hq w).symm))
  exact ⟨⟨q,cq⟩,fun w=>⟨f i w,small w,hq w⟩⟩
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.a_one_sided_raw_end_limit_has_arbitrarily_shallow_genuine_continuous_lowest_material_sections_over_every_compact_regular_piece_of_its_central_plane
