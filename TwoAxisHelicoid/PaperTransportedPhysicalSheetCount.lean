import TwoAxisHelicoid.PaperPhysicalSheetBandCover

noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Topology
open scoped Topology

/-- The cardinality of the actual interval of height hits is invariant
under continuation through a physical normal strip, including the two
edge sheets in the count. -/
theorem transported_strip_height_count {B:Type*} [TopologicalSpace B]
    (A:B→Set ℝ)
    (cov:IsCoveringMap (fun p:↥({w:B×ℝ|w.2∈A w.1}:Set (B×ℝ))=>p.1.1))
    (fin:∀ b,((fun p:↥({w:B×ℝ|w.2∈A w.1}:Set (B×ℝ))=>p.1.1) ⁻¹' {b}).Finite)
    {x y:B} (γ:Path x y) : (A x).Finite ∧ (A y).Finite ∧ Nat.card (A x)=Nat.card (A y) := by
  let D: Set (B×ℝ):={w|w.2∈A w.1}
  let f:D→B:=fun p=>p.1.1
  let E (b:B): (f ⁻¹' {b})≃(A b) := {
    toFun:=fun p=>⟨p.1.1.2,by
      have hb:f p.1=b:=p.2
      exact (congrArg (fun b=>p.1.1.2∈A b) hb).mp p.1.2⟩
    invFun:=fun t=>⟨⟨(b,t.1),t.2⟩,rfl⟩
    left_inv:=by
      intro p
      apply Subtype.ext;apply Subtype.ext
      exact Prod.ext (show f p.1=b from p.2).symm rfl
    right_inv:=fun _=>rfl }
  have finite (b:B):(A b).Finite:=by
    let : Finite (f ⁻¹' {b}):=fin b
    exact Finite.of_equiv _ (E b)
  let e:=Equiv.ofBijective _ (cov.monodromy_bijective (.mk γ))
  exact ⟨finite _,finite _,Nat.card_congr ((E x).symm.trans (e.trans (E y)))⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.transported_strip_height_count
