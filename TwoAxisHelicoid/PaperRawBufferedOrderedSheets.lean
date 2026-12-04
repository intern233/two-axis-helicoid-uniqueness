import TwoAxisHelicoid.PaperRawMaterialWordEndpoints
import TwoAxisHelicoid.PaperPhysicalRankWindow
import TwoAxisHelicoid.PaperBufferedMaterialRanks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- Original sheets with strictly ordered rank representatives. On an overlap a real pair of tracks exists whenever either the departing or the arriving amplitude is active, including the outer boundary of the finite cutoff. -/
theorem BlowdownRegularAtlas.original_ordered_sheets_realize_buffered_amplitudes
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
      ∀ {ι:Type} [Fintype ι] [DecidableEq ι],∀ o∈Ω,∀ γ:ι→C(unitInterval,ℂ),
        (∀ i,γ i 0=o) → (∀ i,γ i 1=o) → (∀ i t,γ i t∈Ω) →
        ∀ n:ℕ,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in (l:Filter ℕ),
          let Z:=fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)
          let H:=fun z=>{t:ℝ|X z+t • V z∈range Z}
          let hit:=fun i (g:C(unitInterval,ℝ))=>∀ t,g t∈H (γ i t)
          ∃ D:ι→ℤ,let w:=bufferedMaterialAmplitude n D
          (∑' s:ℤ,w s^2=1) ∧ (∀i,∑' s:ℤ,(w s-w (s+D i))^2≤2/((n:ℝ)+1)) ∧
          ∀ b∈H o,∀ c∈H o,|b|<d → |c|<d → b<c → ∃ E G:ℤ→ℝ,E 0=b ∧ G 0=c ∧
            StrictMonoOn E (integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1)) ∧
            StrictMonoOn G (integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1)) ∧
            (∀ s∈integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1),E s∈H o ∧ G s∈H o ∧ E s<G s ∧ |E s|<ε ∧ |G s|<ε) ∧
            ∀ s:ℤ,∀ i,w s≠0 ∨ w (s+D i)≠0 → ∃ u v:C(unitInterval,ℝ),u 0=E s ∧ v 0=G s ∧ u 1=E (s+D i) ∧ v 1=G (s+D i) ∧
              hit i u ∧ hit i v ∧ ∀ t,u t<v t ∧ |u t|<ε ∧ |v t|<ε := by
  classical
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom ι fin de o inside γ at0 at1 paths n ε ep
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let Z:=fun (j:ℕ) (q:s.carrier)=>a j • coordinateToEuclidean (s.position q)
  let H:=fun j z=>{t:ℝ|X z+t • V z∈range (Z j)}
  let hit:=fun (j:ℕ) (i:ι) (g:C(unitInterval,ℝ))=>∀ t,g t∈H j (γ i t)
  let K:Set ℂ:={o}∪⋃ i,range (γ i)
  have compact:IsCompact K:=isCompact_singleton.union (isCompact_iUnion fun i=>isCompact_range (γ i).continuous)
  have inK (i:ι) (t:unitInterval):γ i t∈K:=Or.inr (mem_iUnion.mpr ⟨i,mem_range_self t⟩)
  have Ksub:K⊆Ω:=union_subset (singleton_subset_iff.mpr inside) (iUnion_subset fun i=>range_subset_iff.mpr (paths i))
  obtain ⟨r,rp,ranks⟩:=A.all_small_based_returns_act_by_rank_translation hN_cont hN_unit hN_perp
    hfiner regular hits outside reg F Ω op sf geom K compact Ksub o (Or.inl rfl)
  have ends (j:ℕ) (i:ι) (g:C(unitInterval,ℝ)) (ok:hit j i g):g 1∈H j o:=by simpa only [at1] using ok 1
  have lifts (i:ι) (ε:ℝ) (ep:0<ε):∃ d:ℝ,0<d ∧ ∀ᶠ j in (l:Filter ℕ),∀ b∈H j o,|b|<d →
        ∃ g:C(unitInterval,ℝ),g 0=b ∧ hit j i g ∧ ∀t,|g t|<ε:=by
    obtain ⟨d,dp,one⟩:=A.original_sheets_continue_along_any_path hN_cont hN_unit hN_perp hfiner regular hits outside
       reg F Ω op sf geom (γ i) (paths i) ε ep
    refine ⟨d,dp,one.mono ?_⟩
    intro j step b hb bs
    obtain ⟨g,g0,all⟩:=step b bs ((at0 i) ▸ hb)
    exact ⟨g,g0,fun t=>(all t).2,fun t=>(all t).1⟩
  have ranked:∀ᶠ j in (l:Filter ℕ),∃ R:ℝ→ℤ,StrictMonoOn R (H j o∩Icc (-r) r) ∧ ∃ D:ι→ℤ,
      ∀ i g,hit j i g → (∀t,|g t|<r) → R (g 1)=R (g 0)+D i := by
    filter_upwards [ranks] with j data
    obtain ⟨R,strict,all⟩:=data
    choose D tracks using fun i=>all (γ i) (at0 i) (at1 i) (inK i)
    refine ⟨R,strict,D,?_⟩
    intro i g hg small
    exact tracks i g (fun t=>⟨abs_le.mp (small t).le,hg t⟩)
  obtain ⟨u,up,ordered⟩:=A.compact_sheet_transport_order_and_uniqueness hN_cont hN_unit hN_perp hfiner regular hits outside
    reg F Ω op sf geom K compact Ksub
  let δ:=min ε u
  have ep':0<δ:=lt_min ep up
  obtain ⟨a',ap,raw⟩:=material_rank_window_with_all_edges (fun j=>H j o) hit ends lifts rp ranked
    (Fintype.card ι*n+Fintype.card ι) δ ep'
  refine ⟨min a' r,lt_min ap rp,?_⟩
  filter_upwards [raw,ordered] with j rows order
  obtain ⟨R,D,mono,mat⟩:=rows
  refine ⟨D,(buffered_material_amplitude_estimates n D).1,(buffered_material_amplitude_estimates n D).2,?_⟩
  intro b hb c hc bs cs lt
  obtain ⟨E,E0,HE,edgeE⟩:=mat b hb (bs.trans_le (min_le_left _ _))
  obtain ⟨G,G0,HG,edgeG⟩:=mat c hc (cs.trans_le (min_le_left _ _))
  have rb: R b<R c:=mono ⟨hb,abs_le.mp (bs.trans_le (min_le_right _ _)).le⟩ ⟨hc,abs_le.mp (cs.trans_le (min_le_right _ _)).le⟩ lt
  have separate (s:ℤ) (hs:s∈integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1)):E s<G s:=by
    by_contra! reverse
    have bad:=mono.monotoneOn (HG s hs).1 (HE s hs).1 reverse
    rw [(HG s hs).2.2,(HE s hs).2.2] at bad
    omega
  have sorted (a:ℝ) (P:ℤ→ℝ) (trueRank:∀ s∈integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1),
        P s∈H j o∩Icc (-r) r ∧ R (P s)=R a+s) :
      StrictMonoOn P (integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1)):=by
    intro s hs t ht st
    by_contra! reverse
    have inc:=mono.monotoneOn (trueRank t ht).1 (trueRank s hs).1 reverse
    rw [(trueRank t ht).2,(trueRank s hs).2] at inc
    omega
  refine ⟨E,G,E0,G0,sorted b E (fun s hs=>⟨(HE s hs).1,(HE s hs).2.2⟩),
    sorted c G (fun s hs=>⟨(HG s hs).1,(HG s hs).2.2⟩),fun s hs=>⟨(HE s hs).1.1,(HG s hs).1.1,separate s hs,
    (HE s hs).2.1.trans_le (min_le_left _ _),(HG s hs).2.1.trans_le (min_le_left _ _)⟩,?_⟩
  intro s i active
  have hs:=buffered_material_amplitude_edge_reachable n D s i active
  obtain ⟨g,g0,g1,lg,sg⟩:=edgeE s hs i
  obtain ⟨h,h0,h1,lh,sh⟩:=edgeG s hs i
  have start:g 0<h 0:=by rw [g0,h0];exact separate s (integerWordWindow_mono D (Nat.le_succ _) hs)
  have compare:=(order (γ i) (inK i) g h g.continuous h.continuous
    (fun t=>⟨(sg t).trans_le (min_le_right _ _),(sh t).trans_le (min_le_right _ _)⟩) lg lh).2 start
  exact ⟨g,h,g0,h0,g1,h1,lg,lh,fun t=>⟨compare t,(sg t).trans_le (min_le_left _ _),(sh t).trans_le (min_le_left _ _)⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.original_ordered_sheets_realize_buffered_amplitudes
