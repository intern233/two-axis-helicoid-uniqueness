import TwoAxisHelicoid.PaperMaterialWordCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function

namespace MaterialDiskRoutes
variable {ι : Type*} {o : ℂ} {Ω : Set ℂ} (G : MaterialDiskRoutes ι o Ω)

def displacement (D : G.Edge→ℤ) (i j : ι) : ℤ := by
  classical
  exact if h : (G.disk i ∩ G.disk j).Nonempty then D ⟨(i,j),h⟩ else 0

theorem displacement_eq (D : G.Edge→ℤ) (i j : ι) (h : (G.disk i ∩ G.disk j).Nonempty) :
    G.displacement D i j = D ⟨(i,j),h⟩ := by classical simp [displacement,h]

end MaterialDiskRoutes

/-- The integer transition cocycle on a triple overlap follows from
injectivity of the physical lower sheets at one actual point. No
abstract covering-space cocycle is postulated. -/
theorem MaterialWordCharts.displacement_cocycle {ι : Type*} {o : ℂ} {Ω : Set ℂ}
    {G : MaterialDiskRoutes ι o Ω} {N : ℕ} {D : G.Edge→ℤ} {H : ℂ→Set ℝ}
    {P : ι→(ℂ→ℝ)→Prop} (C : MaterialWordCharts G N D H P) (pos : 1≤N)
    (i j k : ι) {z : ℂ} (hi : z∈G.disk i) (hj : z∈G.disk j) (hk : z∈G.disk k) :
    G.displacement D i j + G.displacement D j k = G.displacement D i k := by
  let a : G.Edge := ⟨(i,j),⟨z,hi,hj⟩⟩
  let b : G.Edge := ⟨(j,k),⟨z,hj,hk⟩⟩
  let c : G.Edge := ⟨(i,k),⟨z,hi,hk⟩⟩
  have zero : (0:ℤ)∈integerWordWindow D N := ⟨[],by simp,by simp⟩
  have middle : (0:ℤ)+D a∈integerWordWindow D N := ⟨[a],by simpa using pos,by simp⟩
  let X : integerWordWindow D (N+1) := ⟨0+D a+D b,integerWordWindow_next D middle b⟩
  let Y : integerWordWindow D (N+1) := ⟨0+D c,integerWordWindow_next D zero c⟩
  have first := (C.transition a 0 zero).1 (show z∈G.disk a.val.1 ∩ G.disk a.val.2 from ⟨hi,hj⟩)
  have second := (C.transition b (0+D a) middle).1 (show z∈G.disk b.val.1 ∩ G.disk b.val.2 from ⟨hj,hk⟩)
  have third := (C.transition c 0 zero).1 (show z∈G.disk c.val.1 ∩ G.disk c.val.2 from ⟨hi,hk⟩)
  have same : C.lower X k z = C.lower Y k z := second.symm.trans (first.symm.trans third)
  have xy : X=Y := (C.increasing k z hk).1.injective same
  have val:=congrArg Subtype.val xy
  change 0+D a+D b=0+D c at val
  simpa only [G.displacement_eq D i j a.property,G.displacement_eq D j k b.property,
    G.displacement_eq D i k c.property,zero_add] using val

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.MaterialWordCharts.displacement_cocycle
