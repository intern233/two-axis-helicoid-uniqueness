import TwoAxisHelicoid.PaperSpinDbarChartLaw
import TwoAxisHelicoid.CompactCurveChartPartition

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Bundle
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]

/-- Finite nested patches for the Dolbeault parametrix of a complex line on a compact
Riemann surface. The input supports lie in both trivializations. The outer plane
cutoffs equal one near the input and have compact support within the joint chart. -/
structure SpinDbarPatchCover where
  points : Finset Y
  weight : points → Y → ℝ
  sum_one : ∀ y, ∑ i,weight i y=1
  nonneg : ∀ i y,0≤weight i y
  smooth : ∀ i, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (weight i)
  inside : ∀ i,tsupport (weight i) ⊆ spinLocalChartDomain E i.val
  cutoff : points → ℂ → ℂ
  cutoff_smooth : ∀ i,ContDiff ℝ ∞ (cutoff i)
  cutoff_compact : ∀ i,HasCompactSupport (cutoff i)
  cutoff_one : ∀ i z,z∈(chartAt ℂ i.val) '' tsupport (weight i) → cutoff i =ᶠ[𝓝 z] (fun _=>1)
  cutoff_inside : ∀ i,tsupport (cutoff i) ⊆ (chartAt ℂ i.val) '' spinLocalChartDomain E i.val

theorem originalSpinAtlas_nonempty_dbarPatchCover : Nonempty (SpinDbarPatchCover E) := by
  classical
  let _ := complex_curve_underlying_real_manifold Y
  let U := spinLocalChartDomain E
  have op (x : Y) : IsOpen (U x) := (chartAt ℂ x).open_source.inter (trivializationAt ℂ E x).open_baseSet
  have self (x : Y) : x∈U x := ⟨mem_chart_source ℂ x,mem_baseSet_trivializationAt ℂ E x⟩
  obtain ⟨C,all⟩ := isCompact_univ.elim_finite_subcover U op
    (show (univ : Set Y)⊆⋃ x, U x from fun x _ => mem_iUnion.mpr ⟨x,self x⟩)
  have cv : (univ : Set Y)⊆⋃ i : C, U i.1 := by
    intro x hx
    obtain ⟨i,hi,inside⟩ := mem_iUnion₂.mp (all hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,inside⟩
  obtain ⟨ρ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,ℂ) isClosed_univ (fun i : C => U i.1)
    (fun i => op i.1) cv
  let K (i : C) := (chartAt ℂ i.val) '' tsupport (ρ i)
  let V (i : C) := (chartAt ℂ i.val) '' U i.val
  have Kc (i : C) : IsCompact (K i) := (isClosed_tsupport (ρ i)).isCompact.image_of_continuousOn
    ((chartAt ℂ i.val).continuousOn.mono (fun x hx=> (sub i hx).1))
  have Vo (i : C) : IsOpen (V i) := (chartAt ℂ i.val).isOpen_image_of_subset_source (op i.val) (fun _ hx=>hx.1)
  have makeCut (i : C) : ∃ cut : ℂ → ℂ, ContDiff ℝ ∞ cut ∧ HasCompactSupport cut ∧
      (∀ z∈K i,cut =ᶠ[𝓝 z] (fun _=>1)) ∧ tsupport cut ⊆ V i := by
    obtain ⟨L,Lc,Ki,Lv⟩ := exists_compact_between (Kc i) (Vo i) (image_mono (sub i))
    obtain ⟨c,one,zero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,ℂ) (n:=⊤) (Kc i).isClosed Ki
    let cut := fun z : ℂ => (c z : ℂ)
    have support : tsupport cut ⊆ L := by
      apply (closure_minimal ?_ Lc.isClosed)
      intro x hx
      by_contra out
      exact hx (by simp [cut,zero x out])
    refine ⟨cut,Complex.ofRealCLM.contDiff.comp c.contMDiff.contDiff,
      Lc.of_isClosed_subset (isClosed_tsupport cut) support,?_,support.trans Lv⟩
    intro z hz
    filter_upwards [one.filter_mono (nhds_le_nhdsSet hz)] with x h
    simp [cut,h]
  choose cut cs cc co ci using makeCut
  exact ⟨⟨C,fun i=>ρ i,fun x=> by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x),
    ρ.nonneg,fun i=>(ρ i).contMDiff,sub,cut,cs,cc,co,ci⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinAtlas_nonempty_dbarPatchCover
