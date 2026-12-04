import TwoAxisHelicoid.PaperRawTransportOrder
import TwoAxisHelicoid.PaperRawSheetTransportCount
import TwoAxisHelicoid.PaperCommonSheetRank

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- On a compact parameter window one integer rank works simultaneously
for every based loop. Each small original lift changes that rank by an
integer depending on the loop and the original index, independently of
the starting sheet. No monodromy or covering hypothesis is assumed. -/
theorem BlowdownRegularAtlas.all_small_based_returns_act_by_rank_translation
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ K:Set ℂ,IsCompact K → K⊆Ω → ∀ o∈K,∃ r:ℝ,0<r ∧ ∀ᶠ j in (l:Filter ℕ),
        let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
        let H:=fun z:ℂ=>{b:ℝ|X z+b • V z∈range Z}
        ∃ rank:ℝ→ℤ, StrictMonoOn rank (H o ∩ Icc (-r) r) ∧
          ∀ γ:C(unitInterval,ℂ),γ 0=o → γ 1=o → (∀ t,γ t∈K) → ∃ d:ℤ,
            ∀ g:C(unitInterval,ℝ),(∀ t,g t∈Icc (-r) r ∧ g t∈H (γ t)) →
              rank (g 1)=rank (g 0)+d := by
  classical
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom K compact sub o ok
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  obtain ⟨e,ep,count⟩:=A.compact_sheet_transport_preserves_count hN_cont hN_unit hN_perp hfiner regular hits outside
    reg F Ω op sf geom K compact sub
  obtain ⟨a',ap,ord⟩:=A.compact_sheet_transport_order_and_uniqueness hN_cont hN_unit hN_perp hfiner regular hits outside
    reg F Ω op sf geom K compact sub
  let r:=min e a'/2
  have rp:0<r:=half_pos (lt_min ep ap)
  have re:r<e:=(half_lt_self (lt_min ep ap)).trans_le (min_le_left _ _)
  have ra:r<a':=(half_lt_self (lt_min ep ap)).trans_le (min_le_right _ _)
  refine ⟨r,rp,?_⟩
  filter_upwards [count,ord] with j counts orders
  let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
  let H:=fun z:ℂ=>{b:ℝ|X z+b • V z∈range Z}
  let S:=H o∩Icc (-r) r
  let constPath:C(unitInterval,ℂ):=ContinuousMap.const _ o
  have emb:IsClosedEmbedding Z:=(Homeomorph.smulOfNeZero (a j) (A.positive j).ne').isClosedEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have close:IsClosed (H o):=emb.isClosed_range.preimage
    (show Continuous (fun b:ℝ=>X o+b • V o) from continuous_const.add (continuous_id.smul continuous_const))
  have finite:S.Finite:=by
    apply finite_closed_height_window close
    intro p pin q qin lt
    have c:=counts constPath (fun _=>ok) (fun _=>p) (fun _=>q) continuous_const continuous_const
      (fun _=>⟨lt,(neg_lt_neg re).trans_le pin.2.1,qin.2.2.trans_lt re⟩)
      (fun _=>pin.1) (fun _=>qin.1)
    have swap:(H o∩Icc p q)={b:ℝ|b∈Icc p q ∧ b∈H o}:=by ext;exact and_comm
    rw [swap];exact c.1 0
  let W:={γ:C(unitInterval,ℂ)//γ 0=o ∧ γ 1=o ∧ ∀ t,γ t∈K}
  let good (w:W) (g:C(unitInterval,ℝ)):=∀ t,g t∈Icc (-r) r ∧ g t∈H (w.1 t)
  let R:=fun (w:W) (x y:ℝ)=>∃ g:C(unitInterval,ℝ),good w g ∧ g 0=x ∧ g 1=y
  have land (w:W) {g:C(unitInterval,ℝ)} (h:good w g): g 0∈S ∧ g 1∈S := by
    obtain ⟨i0,h0⟩:=h 0
    obtain ⟨i1,h1⟩:=h 1
    rw [w.2.1] at h0
    rw [w.2.2.1] at h1
    exact ⟨⟨h0,i0⟩,h1,i1⟩
  have ordG (w:W) {g h:C(unitInterval,ℝ)} (gok:good w g) (hok:good w h):
      (g 0=h 0 → (g:unitInterval→ℝ)=h) ∧ (g 0<h 0 → ∀ t,g t<h t) :=
    orders w.1 w.2.2.2 g h g.continuous h.continuous
      (fun t=>⟨(abs_le.mpr (gok t).1).trans_lt ra,(abs_le.mpr (hok t).1).trans_lt ra⟩)
      (fun t=>(gok t).2) (fun t=>(hok t).2)
  obtain ⟨rank,strict,trans⟩:=common_height_rank_for_ordered_returns (H o) finite R
    (by rintro w _ _ ⟨g,h,rfl,rfl⟩;exact land w h)
    (by rintro w _ _ _ ⟨g,h,rfl,rfl⟩ ⟨k,hk,k0,rfl⟩;exact congrFun ((ordG w h hk).1 k0.symm) 1)
    (by rintro w _ _ _ _ ⟨g,h,rfl,rfl⟩ ⟨k,hk,rfl,rfl⟩ lt;exact (ordG w h hk).2 lt 1)
    (by
      rintro w _ _ _ _ ⟨g,h,rfl,rfl⟩ ⟨k,hk,rfl,rfl⟩ lt
      have order:∀ t,g t<k t:=(ordG w h hk).2 lt
      have cc:=(counts w.1 w.2.2.2 g k g.continuous k.continuous
        (fun t=>⟨order t,(neg_lt_neg re).trans_le (h t).1.1,(hk t).1.2.trans_lt re⟩)
        (fun t=>(h t).2) (fun t=>(hk t).2)).2
      change Nat.card {b:ℝ|b∈Icc (g 0) (k 0) ∧ b∈H (w.1 0)}=
        Nat.card {b:ℝ|b∈Icc (g 1) (k 1) ∧ b∈H (w.1 1)} at cc
      rw [w.2.1,w.2.2.1] at cc
      have swap (p q:ℝ) : (H o∩Icc p q)={b:ℝ|b∈Icc p q ∧ b∈H o}:=by ext;exact and_comm
      rw [swap,swap];exact cc)
  refine ⟨rank,strict,?_⟩
  intro γ h0 h1 kin
  obtain ⟨d,hd⟩:=trans ⟨γ,h0,h1,kin⟩
  exact ⟨d,fun g hg=>hd (g 0) (g 1) ⟨g,hg,rfl,rfl⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.all_small_based_returns_act_by_rank_translation
