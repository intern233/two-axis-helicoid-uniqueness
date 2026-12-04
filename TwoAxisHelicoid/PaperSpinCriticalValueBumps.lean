import TwoAxisHelicoid.PaperSpinRegularFiberCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology Manifold ContDiff SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Simultaneous finite, disjoint, locally constant height adjustments
near marked points, with compact support in a prescribed open set. -/
theorem spin_finite_marked_height_offset {I : Type} [Fintype I] (x : I→Y) (inj : Function.Injective x)
    {O : Set Y} (op : IsOpen O) (inc : ∀ i,x i∈O) (k : I→ℝ) :
    ∃ h : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ h ∧ HasCompactSupport h ∧ tsupport h⊆O ∧
      ∀ i,h =ᶠ[𝓝 (x i)] (fun _=>k i) := by
  classical
  obtain ⟨W,wo,inside,sep⟩ := finite_disjoint_compacts_have_disjoint_opens (fun i=>({x i}:Set Y))
    (fun _=>isCompact_singleton) (fun i j ne=>Set.disjoint_singleton.mpr (inj.ne ne))
  choose b _ sub using fun i=>(SmoothBumpFunction.nhds_basis_tsupport (I:=Rplane) (x i)).mem_iff.mp
    (((wo i).inter op).mem_nhds ⟨inside i (mem_singleton _),inc i⟩)
  let h := fun y=>∑ i,k i*b i y
  let C := ⋃ i,tsupport (b i)
  have cc : IsCompact C := isCompact_iUnion (fun i=>(b i).hasCompactSupport)
  have sup : tsupport h⊆C := by
    apply closure_minimal _ cc.isClosed
    intro y hy
    by_contra out
    have z (i:I) : b i y=0 := image_eq_zero_of_notMem_tsupport (fun m=>out (mem_iUnion.mpr ⟨i,m⟩))
    exact hy (by simp [h,z])
  refine ⟨h,contMDiff_finsetSum (fun i _=>contMDiff_const.mul (b i).contMDiff),
    cc.of_isClosed_subset (isClosed_tsupport _) sup,sup.trans (iUnion_subset (fun i=>(sub i).trans inter_subset_right)),?_⟩
  intro i
  have ev (j:I) (ne:j≠i) : (b j : Y→ℝ) =ᶠ[𝓝 (x i)] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro m
    exact Set.disjoint_left.mp (sep ne) (sub j m).1 (inside i (mem_singleton _))
  have all : ∀ᶠ y in 𝓝 (x i), ∀ j, j≠i → b j y=0 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases ne : j=i
    · exact Eventually.of_forall (fun _ n=>(n ne).elim)
    · exact (ev j ne).mono (fun _ hy _=>hy)
  filter_upwards [(b i).eventuallyEq_one,all] with y one others
  change ∑ j,k j*b j y=k i
  rw [Finset.sum_eq_single i,show b i y=1 from one,mul_one]
  · intro j _ ne
    rw [others j ne,mul_zero]
  · simp

theorem spin_avoid_finite_height_collisions {I : Type} [Finite I] (f k : I→ℝ) (ik : Function.Injective k)
    {ε : ℝ} (ep : 0<ε) : ∃ t∈Ioo 0 ε,Function.Injective (fun i=>f i+t*k i) := by
  let B := range (fun p : I × I=>(f p.2-f p.1)/(k p.1-k p.2))
  have fb : B.Finite := finite_range _
  obtain ⟨t,small,avoid⟩ := (Ioo_infinite ep).exists_notMem_finite fb
  refine ⟨t,small,?_⟩
  intro i j eq
  by_contra ne
  apply avoid
  refine ⟨(i,j),?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr (ik.ne ne))).mpr
  change f i+t*k i=f j+t*k j at eq
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_finite_marked_height_offset
#print axioms TwoAxisHelicoid.Paper.spin_avoid_finite_height_collisions
