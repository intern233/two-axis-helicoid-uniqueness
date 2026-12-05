import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric
open scoped Topology ContDiff Manifold
/-- For any interior testing radius and slope, one inner-scale cutoff works
for every point of a macroscopic ring and every actual marked graph. -/
theorem original_anchored_graph_estimates_at_any_prescribed_interior_testing_scale
    (L R σ:ℝ)(n:ℕ)(Rp:0<R)(full:R<L)(sp:0<σ)(turns:1≤n):
    let r:=R/2
    ∃δ>0,δ≤r/2 ∧ δ≤σ*R ∧ ∀(s:PaperSurface)(a:ℝ)(q:s.carrier){ℓ b:ℝ},
      0<ℓ → ℓ<δ → ∀G:OriginalAnchoredBlowupGraph
        (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b,
      (almostFlatLogRegion r R G.α n⊆almostFlatLogRegion (ℓ/4) L G.α n) ∧
      (almostFlatLogRegion r R G.α n).Nonempty ∧
      ∀w∈almostFlatLogRegion r R G.α n,r≤Real.exp w.re ∧ Real.exp w.re≤R ∧ |G.u w|≤2*σ*R:=by
  intro r
  have rp:0<r:=half_pos Rp
  have wid:r<R:=half_lt_self Rp
  let C:=3+σ*(2*Real.pi*n)
  have cp:0<C:=by dsimp [C];positivity
  let δ:=min (r/2) (min (σ*R) (σ*R/C))
  have dp:0<δ:=lt_min (half_pos rp) (lt_min (mul_pos sp Rp) (div_pos (mul_pos sp Rp) cp))
  refine ⟨δ,dp,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro s a q ℓ b ep tiny G
  have el:ℓ≤r:=(tiny.le.trans (min_le_left _ _)).trans (half_le_self rp.le)
  have low:ℓ/4<r:=by linarith
  have sub:almostFlatLogRegion r R G.α n⊆almostFlatLogRegion (ℓ/4) L G.α n:=fun _ hw=>
    ⟨(Real.log_lt_log (by positivity) low).trans hw.1,hw.2.1.trans (Real.log_lt_log Rp full),hw.2.2⟩
  have room:G.α<G.α+2*Real.pi*(n:ℝ):=by
    have np:0<(n:ℝ):=by exact_mod_cast (show 0<n from turns)
    exact lt_add_of_pos_right _ (by positivity)
  have wmid:(⟨(Real.log r+Real.log R)/2,(G.α+(G.α+2*Real.pi*(n:ℝ)))/2⟩:ℂ)∈almostFlatLogRegion r R G.α n:=by
    have order:=Real.log_lt_log rp wid
    refine ⟨?_,?_,?_,?_⟩ <;> dsimp <;> linarith
  refine ⟨sub,⟨_,wmid⟩,?_⟩
  intro w hw
  have radial:Real.log ℓ≤w.re:=(Real.log_le_log ep el).trans hw.1.le
  have ht:=G.height_le_of_inner_anchor (fun v=>(map_smul coordinateToEuclidean a (s.position v)).symm)
    ep (el.trans_lt (wid.trans full)) sp.le (sub hw) radial
  have ee:r≤Real.exp w.re:=by rw [←Real.exp_log rp];exact Real.exp_le_exp.mpr hw.1.le
  have hi:Real.exp w.re≤R:=by rw [←Real.exp_log Rp];exact Real.exp_le_exp.mpr hw.2.1.le
  have size:ℓ*C≤σ*R:=(le_div_iff₀ cp).mp (tiny.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  dsimp only [C] at size
  exact ⟨ee,hi,by nlinarith only [ht,size,mul_le_mul_of_nonneg_left hi sp.le]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_anchored_graph_estimates_at_any_prescribed_interior_testing_scale

