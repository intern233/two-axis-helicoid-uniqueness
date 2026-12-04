import TwoAxisHelicoid.PaperRawMaterialCommutator
import TwoAxisHelicoid.PaperFiniteCommutingTransport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- A uniformly small genuine seed realizes all bounded words on a finite family of based paths. The endpoint only depends on the integer rank displacement, even when different words have the same displacement. -/
theorem BlowdownRegularAtlas.original_material_words_have_abelian_endpoints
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
      ∀ {ι:Type} [Finite ι],∀ o∈Ω,∀ γ:ι→C(unitInterval,ℂ),
        (∀ i,γ i 0=o) → (∀ i,γ i 1=o) → (∀ i t,γ i t∈Ω) →
        ∀ N:ℕ,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in (l:Filter ℕ),
          let Z:=fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)
          let H:=fun z=>{t:ℝ|X z+t • V z∈range Z}
          let hit:=fun i (g:C(unitInterval,ℝ))=>∀ t,g t∈H (γ i t)
          ∃ R:ℝ→ℤ,∃ D:ι→ℤ,∀ b∈H o,|b|<d → ∃ E:({w:List ι // w.length≤N}→ℝ),
           (∀ w,E w∈H o ∧ |E w|<ε ∧ MaterialWord hit ε w.1 b (E w) ∧ R (E w)=R b+(w.1.map D).sum) ∧
           ∀ u v,(u.1.map D).sum=(v.1.map D).sum → E u=E v := by
  classical
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom ι fin o inside γ at0 at1 paths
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
  apply finite_ranked_material_transport (fun j=>H j o) hit ends lifts rp
  filter_upwards [ranks] with j data
  obtain ⟨R,strict,all⟩:=data
  choose D tracks using fun i=>all (γ i) (at0 i) (at1 i) (inK i)
  refine ⟨R,strict,D,?_⟩
  intro i g hg small
  exact tracks i g (fun t=>⟨abs_le.mp (small t).le,hg t⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.original_material_words_have_abelian_endpoints
