import TwoAxisHelicoid.PaperOrdinarySpectatorResolution

/-! At every surviving multiple value the traces of the entire compact family
agree on an open neighborhood. Both old removed pieces and new pieces have been
confined to the same closed neighborhood of the crossing. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology ContDiff Manifold

theorem SpinFiberParam.range {X X' Y : Type} {A : X→Y} {A' : X'→Y} (equiv : SpinFiberParam A A') :
    Set.range A=Set.range A' := by
  obtain ⟨e,h⟩ := equiv
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e a,(h a).symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,h a⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem compact_spectator_resolution_preserves_trace_germs
    {X Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]
    (A : C(X,Y)) (D : C(Z,Y)) (i j : ℝ→X)
    (opArcs : ∀ ε>0,IsOpen (i '' Ioo (-ε) ε ∪ j '' Ioo (-ε) ε))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (A ∘ i)) (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (A ∘ j))
    (cross : A (i 0)=A (j 0)) (ne : i 0≠j 0)
    (fiber : ∀ x,A x=A (i 0) → x=i 0 ∨ x=j 0) (away : ∀ z,D z≠A (i 0))
    (fin : (spinCurveMultipleImage (spinSumMap D A)).Finite)
    (ordinary : ∀ x y z,spinNoTripleAt (spinSumMap D A) x y z)
    (W : TopologicalSpace.Opens Y) (cw : A (i 0)∈W) (bound : ℝ) (hp : 0<bound)
    (tr : crossingDeterminant (deriv (chartAt ℂ (A (i 0)) ∘ (A ∘ i)) 0)
      (deriv (chartAt ℂ (A (i 0)) ∘ (A ∘ j)) 0)≠0) :
    ∃ (N : TopologicalSpace.Opens Y) (R : SurfaceCrossingResolution (A ∘ i) (A ∘ j) N),
      let B := spinCutExterior (fun t=>Sum.inr (i t) : ℝ → Z ⊕ X) (fun t=>Sum.inr (j t)) R.scale
      let F := spinResolvedMap (spinSumMap D A) B R.first R.second
      A (i 0)∈N ∧ N≤W ∧ R.scale<bound ∧
      spinCurveMultipleImage F=spinCurveMultipleImage (spinSumMap D A) \ {A (i 0)} ∧
      (spinCurveMultipleImage F).ncard+1=(spinCurveMultipleImage (spinSumMap D A)).ncard ∧
      (∀ q∈N,q∉spinCurveMultipleImage F) ∧ (∀ x y z,spinNoTripleAt F x y z) ∧
      ∀ q∈spinCurveMultipleImage F,∀ᶠ z in 𝓝 q,z∈range (spinSumMap D A) ↔ z∈range F := by
  let T := spinSumMap D A
  let p := A (i 0)
  let M := spinCurveMultipleImage T
  let S := (W:Set Y)∩(M \ {p})ᶜ
  have os : IsOpen S := W.isOpen.inter (fin.sdiff (t:={p})).isClosed.isOpen_compl
  have ps : p∈S := ⟨cw,fun z=>z.2 rfl⟩
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace ℂ Y
  obtain ⟨J,nj,cj,jin⟩ := exists_mem_nhds_isClosed_subset (os.mem_nhds ps)
  let W₀ : TopologicalSpace.Opens Y := ⟨interior J,isOpen_interior⟩
  have p₀ : p∈W₀ := mem_interior_iff_mem_nhds.mpr nj
  have h₁ : (A ∘ i) ⁻¹' J∈𝓝 (0:ℝ) := hu.continuous.continuousAt nj
  have h₂ : (A ∘ j) ⁻¹' J∈𝓝 (0:ℝ) := hv.continuous.continuousAt (by change J∈𝓝 (A (j 0));rw [←cross];exact nj)
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp (inter_mem h₁ h₂)
  obtain ⟨N,R,np,sub,cut,sets,cards,noN,notr⟩ := compact_spectator_resolution_with_ordinary_fibers
    A D i j opArcs hu hv cross ne fiber away fin ordinary W₀ p₀ (min bound (ε/3)) (lt_min hp (by positivity)) tr
  have se := cut.trans_le (min_le_right _ _)
  have loc (t : ℝ) (ht : t∈Ioo (-2*R.scale) (2*R.scale)) : A (i t)∈J ∧ A (j t)∈J := by
    apply near
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have NJ : (N:Set Y)⊆J := fun q h=>interior_subset (sub h)
  refine ⟨N,R,np,fun q h=>(jin (NJ h)).1,cut.trans_le (min_le_left _ _),sets,cards,noN,notr,?_⟩
  intro q hq
  have notJ : q∉J := fun h=>(jin h).2 (sets ▸ hq)
  let l : ℝ → Z ⊕ X := fun t=>Sum.inr (i t)
  let k : ℝ → Z ⊕ X := fun t=>Sum.inr (j t)
  let B := spinCutExterior l k R.scale
  filter_upwards [cj.isOpen_compl.mem_nhds notJ] with v outside
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x∈B := by
      rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
      · exact outside (loc t ht).1
      · exact outside (loc t ht).2
    exact ⟨Sum.inl (⟨x,hx⟩:B),rfl⟩
  · rintro ⟨x,rfl⟩
    rcases x with c|(t|t)
    · exact ⟨c.val,rfl⟩
    · exact (outside (NJ (R.first_in _ (Ioo_subset_Icc_self t.property)))).elim
    · exact (outside (NJ (R.second_in _ (Ioo_subset_Icc_self t.property)))).elim

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_spectator_resolution_preserves_trace_germs
