import TwoAxisHelicoid.PaperSpinChartBumpCores
import TwoAxisHelicoid.PaperSmoothPlanarRealTangent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_compact_smooth_cutoff {K O : Set Y} (compact : IsCompact K) (op : IsOpen O) (inc : K⊆O) :
    ∃ b : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ b ∧ (∀ y,b y∈Icc 0 1) ∧
      (∀ y∈K,b =ᶠ[𝓝 y] 1) ∧ ∀ y∉O,b =ᶠ[𝓝 y] 0 := by
  classical
  obtain ⟨β,hβ⟩ : ∃ β : (a:K) → SmoothBumpFunction Rplane (a:Y), ∀ a,tsupport (β a)⊆O := by
    choose b _ hb using fun a : K => (SmoothBumpFunction.nhds_basis_tsupport (I:=Rplane) (a:Y)).mem_iff.mp (op.mem_nhds (inc a.2))
    exact ⟨b,hb⟩
  let U (a : K) := interior {y : Y | β a y=1}
  obtain ⟨T,cover⟩ := compact.elim_finite_subcover U (fun _=>isOpen_interior) (fun y hy=>
    mem_iUnion.mpr ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.mpr (β ⟨y,hy⟩).eventuallyEq_one⟩)
  have make (s : Finset K) : ∃ b : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ b ∧ (∀ y,b y∈Icc 0 1) ∧
      (∀ i∈s,∀ y∈U i,b =ᶠ[𝓝 y] 1) ∧ ∀ y∉O,b =ᶠ[𝓝 y] 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,contMDiff_const,fun _=>⟨le_rfl,zero_le_one⟩,by simp,fun _ _=>Filter.EventuallyEq.rfl⟩
    | @insert i s _ ih =>
      obtain ⟨b,sb,bb,one,zero⟩ := ih
      let d (y:Y) := 1-(1-β i y)*(1-b y)
      refine ⟨d,contMDiff_const.sub ((contMDiff_const.sub (β i).contMDiff).mul (contMDiff_const.sub sb)),?_,?_,?_⟩
      · intro y
        have h := (β i).mem_Icc (x:=y)
        have k := bb y
        exact ⟨by dsimp [d]; nlinarith [mul_nonneg h.1 (sub_nonneg.mpr k.2),k.1],
          sub_le_self _ (mul_nonneg (by linarith [h.2]) (by linarith [k.2]))⟩
      · intro j hj y hy
        rcases Finset.mem_insert.mp hj with rfl|mem
        · have ev : (β j : Y→ℝ) =ᶠ[𝓝 y] 1 := mem_interior_iff_mem_nhds.mp hy
          filter_upwards [ev] with w hw
          simp [d,hw]
        · filter_upwards [one j mem y hy] with w hw
          simp [d,hw]
      · intro y hy
        have away : y∉tsupport (β i) := fun h=>hy (hβ i h)
        filter_upwards [zero y hy,(isClosed_tsupport (β i)).isOpen_compl.mem_nhds away] with w hw hw'
        simp [d,hw,image_eq_zero_of_notMem_tsupport (show w∉tsupport (β i) from hw')]
  obtain ⟨b,sb,bb,one,zero⟩ := make T
  refine ⟨b,sb,bb,?_,zero⟩
  intro y hy
  obtain ⟨i,mem,h⟩ := mem_iUnion₂.mp (cover hy)
  exact one i mem y h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_compact_smooth_cutoff
