import TwoAxisHelicoid.PaperSpinRealGraphLocalEdge
import TwoAxisHelicoid.PaperCompactSurfaceSingularH1Finite
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology
namespace SpinTwoRealLines
variable {X:Type} [TopologicalSpace X] [T2Space X] (G:SpinTwoRealLines X)

theorem loop_in_span (o:ℝ) {b:X} (p:Path b b) : generalPathEdgeClass p∈G.generatorSpan o := by
  classical
  let U := fun r:ℝ=>(G.projection ∘ p) ⁻¹' (↑(G.vertices.erase r):Set ℝ)ᶜ
  have op (r:ℝ) : IsOpen (U r) := (G.vertices.erase r).finite_toSet.isClosed.isOpen_compl.preimage
    (G.projection.continuous.comp p.continuous)
  have cover (t:unitInterval) : t∈⋃ r,U r := mem_iUnion.mpr ⟨G.projection (p t),Finset.notMem_erase _ _⟩
  obtain ⟨m,mz,mon,⟨N,Nend⟩,refineCover⟩:=exists_monotone_Icc_subset_open_cover_unitInterval op (fun t _=>cover t)
  let γ:=G.pointPotential o
  let W:=G.generatorSpan o
  have ind (j:ℕ) : generalPathEdgeClass (p.subpath (m 0) (m j))+γ (p (m 0))-γ (p (m j))∈W := by
    induction j with
    | zero=>simp only [Path.subpath_self,generalPathEdgeClass_refl,zero_add,sub_self,Submodule.zero_mem]
    | succ j ih=>
      obtain ⟨r,contained⟩:=refineCover j
      let q:=p.subpath (m j) (m (j+1))
      have outside (t:unitInterval) : G.projection (q t)∉G.vertices.erase r := by
        have mem : q t∈range q:=mem_range_self t
        rw [show range q=p '' Icc (m j) (m (j+1)) from p.range_subpath_of_le _ _ (mon (Nat.le_succ j))] at mem
        obtain ⟨v,hv,ev⟩:=mem
        exact ev ▸ contained hv
      have step:=G.local_edge o r q (fun t h=>Classical.byContradiction (fun n=>outside t (Finset.mem_erase.mpr ⟨n,h⟩)))
      have plus:=W.add_mem ih step
      have e:=generalPathEdgeClass_homotopic (Path.Homotopic.subpath_trans_subpath p (m 0) (m j) (m (j+1)))
      rw [generalPathEdgeClass_trans] at e
      rw [←e]
      change _+_+γ (p (m 0))-γ (p (m (j+1)))∈W
      convert plus using 1;dsimp [q,γ];abel
  have last:=ind N
  rw [mz,Nend N le_rfl] at last
  rw [show γ (p 0)=γ (p 1) from congrArg γ (p.source.trans p.target.symm),add_sub_cancel_right] at last
  have eq : generalPathEdgeClass (p.subpath 0 1)=generalPathEdgeClass p :=
    generalPathEdgeClass_congr_points fun t=>by rw [Path.subpath_zero_one];rfl
  rwa [eq] at last

omit [T2Space X] in
theorem path_connected {o:ℝ} (mem:o∈G.vertices) : PathConnectedSpace X := by
  have joined (x:X) : Joined x (G.sheet false o) := by
    exact ⟨(G.sheetPath (G.side x) (G.projection x) o).cast (G.side_eq x).symm
      (G.equal_at_meeting mem (G.side x) false).symm⟩
  exact ⟨⟨G.sheet false o⟩,fun x y=>(joined x).trans (joined y).symm⟩

end SpinTwoRealLines
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinTwoRealLines.loop_in_span
