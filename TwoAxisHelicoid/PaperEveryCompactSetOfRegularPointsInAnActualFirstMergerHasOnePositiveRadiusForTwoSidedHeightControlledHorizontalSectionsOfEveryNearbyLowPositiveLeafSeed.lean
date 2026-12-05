import TwoAxisHelicoid.PaperPositiveSheetsOfEveryActualPrimaryGapLeafAdmitUniformExactHorizontalGraphDisksWithTwoSidedMultiplicativeHeightControlAtAllRegularPointsOfTheCentralFlatFace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- One simultaneous choice of three smallness scales works over a physical compact set, including when its points lie arbitrarily close to different leaves. -/
theorem FirstMergerRawBlowdown.a_compact_regular_face_window_has_one_common_radius_for_all_sufficiently_low_exact_positive_leaf_graphs_with_uniform_two_sided_height_control
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){K:Set E3}(compact:IsCompact K)(regular:∀w∈K,w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃r>0,∀w∈K,∀y∈D.L\D.P,dist y w<r→0<H y→H y<r→
      ∃G:C(ball (P y) r,E3),(∀z,P y=z.val→G z=y) ∧
        ∀z,G z∈D.atlas.leaf y ∧ P (G z)=z.val ∧ H y/2≤H (G z) ∧ H (G z)≤2*H y:=by
  classical
  intro P H
  by_cases non:K.Nonempty
  · choose η ρ δ ep rp dp localGraph using fun w:K=>D.near_each_regular_central_face_point_every_sufficiently_low_positive_primary_leaf_seed_extends_to_a_uniform_horizontal_graph_with_two_sided_multiplicative_height_control flat (regular w w.property)
    let U(w:K):=ball w.val (η w/2)
    obtain ⟨F,cover⟩:=compact.elim_finite_subcover U (fun _=>isOpen_ball) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (ep _))⟩)
    obtain ⟨w,hw⟩:=non
    obtain ⟨v,vF,_⟩:=mem_iUnion₂.mp (cover hw)
    have fne:F.Nonempty:=⟨v,vF⟩
    let amount(z:K):=min (η z/2) (min (ρ z) (δ z))
    let r:=F.inf' fne amount
    have good:0<r:=(Finset.lt_inf'_iff fne).mpr (fun z _=>lt_min (half_pos (ep _)) (lt_min (rp _) (dp _)))
    refine ⟨r,good,?_⟩
    intro x xK y yr near pos low
    obtain ⟨z,zF,xnear⟩:=mem_iUnion₂.mp (cover xK)
    have small:r≤amount z:=Finset.inf'_le _ zF
    have sr:r≤η z/2:=small.trans (min_le_left _ _)
    have sρ:r≤ρ z:=small.trans ((min_le_right _ _).trans (min_le_left _ _))
    have sδ:r≤δ z:=small.trans ((min_le_right _ _).trans (min_le_right _ _))
    have actual:dist y z.val<η z:=by
      change dist x z.val<η z/2 at xnear
      linarith only [dist_triangle y x z.val,near,sr,xnear]
    obtain ⟨G,center,law⟩:=localGraph z y yr actual pos (low.trans_le sδ)
    let k(t:ball (P y) r):ball (P y) (ρ z):=⟨t.val,ball_subset_ball sρ t.property⟩
    refine ⟨⟨fun t=>G (k t),G.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,fun t e=>center (k t) e,fun t=>law (k t)⟩
  · exact ⟨1,zero_lt_one,fun w hw=>(non ⟨w,hw⟩).elim⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.a_compact_regular_face_window_has_one_common_radius_for_all_sufficiently_low_exact_positive_leaf_graphs_with_uniform_two_sided_height_control

