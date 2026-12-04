import TwoAxisHelicoid.PaperSpinHeightTransportParity
import TwoAxisHelicoid.PaperSpinRealizedComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_realized_slice_transport (T:PartialDiffeomorph PI PI (Y×ℝ) (Y×ℝ) ∞)
    {A B:Set Y} {s:ℝ} (fix:∀p∈T.source,(T p).2=p.2)
    (zero:∀x∈A,T (x,0)=(x,0)) (src:∀x∈A,∀t,|t|≤|s|→(x,t)∈T.source)
    (tar:∀y∈B,(y,s)∈T.target)
    (corresp:∀x,(x,s)∈T.source→(x∈A ↔ (T (x,s)).1∈B))
    {z:ZMod 2} (az:spinRealizedOn E μ sq A z) : spinRealizedOn E μ sq B z := by
  obtain ⟨J,inst,u,apart,cover,sv⟩:=az
  have inA (j:J) (q:OrientationCircle):(u j).curve.map q∈A := cover ▸ mem_iUnion.mpr ⟨j,mem_range_self q⟩
  have band (j:J) (q:OrientationCircle) (t:ℝ) (ht:|t|≤|s|):((u j).curve.map q,t)∈T.source := src _ (inA j q) t ht
  let v (j:J):=spinTransportedEmbeddedCircle T fix (u j) s (fun q=>band j q s le_rfl)
  have equal (j:J) (q:OrientationCircle):T ((u j).curve.map q,s)=((v j).curve.map q,s) := Prod.ext rfl (fix _ (band j q s le_rfl))
  refine ⟨J,inst,v,?_,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨q,rfl⟩ ⟨t,eq⟩
    have im:T ((u j).curve.map t,s)=T ((u i).curve.map q,s) := by rw [equal,equal,eq]
    have pre:=T.toOpenPartialHomeomorph.injOn (band j t s le_rfl) (band i q s le_rfl) im
    exact disjoint_left.mp (apart ne) (mem_range_self q) ⟨t,congrArg Prod.fst pre⟩
  · ext y
    constructor
    · rintro ⟨_,⟨j,rfl⟩,q,rfl⟩
      exact (corresp _ (band j q s le_rfl)).mp (inA j q)
    · intro yB
      have yt:=tar y yB
      let p:=T.symm (y,s)
      have ps:p∈T.source := T.map_target yt
      have eq:T p=(y,s) := T.right_inv yt
      have time:s=p.2 := (congrArg Prod.snd eq).symm.trans (fix _ ps)
      have back:(p.1,s)=p := Prod.ext rfl time
      have mp:=corresp p.1 (back.symm ▸ ps)
      rw [back,eq] at mp
      obtain ⟨j,q,hit⟩:=mem_iUnion.mp (cover.symm ▸ mp.mpr yB)
      have same:((u j).curve.map q,s)=p := Prod.ext hit time
      exact mem_iUnion.mpr ⟨j,q,congrArg Prod.fst ((equal j q).symm.trans ((congrArg T same).trans eq))⟩
  · refine (Finset.sum_congr rfl (fun j _=>?_)).trans sv
    exact spin_value_invariant_under_height_translation E μ sq T fix (u j) s (fun q=>zero _ (inA j q)) (band j)

theorem spin_realized_slice_equivalence (T:PartialDiffeomorph PI PI (Y×ℝ) (Y×ℝ) ∞)
    {A B Q:Set Y} {s:ℝ} (aQ:A⊆Q) (bQ:B⊆Q)
    (fix:∀p∈T.source,(T p).2=p.2) (zero:∀x∈Q,T (x,0)=(x,0))
    (tube:∀x∈Q,∀t,|t|≤|s|→(x,t)∈T.source ∩ T.target)
    (corresp:∀x,(x,s)∈T.source→(x∈A ↔ (T (x,s)).1∈B))
    (z:ZMod 2) : spinRealizedOn E μ sq A z ↔ spinRealizedOn E μ sq B z := by
  have inv (p:Y×ℝ) (pt:p∈T.target):(T.symm p).2=p.2 := (fix _ (T.map_target pt)).symm.trans (congrArg Prod.snd (T.right_inv pt))
  constructor
  · exact spin_realized_slice_transport E μ sq T fix (fun x xa=>zero x (aQ xa)) (fun x xa t ht=>(tube x (aQ xa) t ht).1)
      (fun y yb=>(tube y (bQ yb) s le_rfl).2) corresp
  · apply spin_realized_slice_transport E μ sq T.symm inv
    · intro y yb
      have source := (tube y (bQ yb) 0 (by simp)).1
      exact (congrArg T.invFun (zero y (bQ yb)).symm).trans (T.left_inv source)
    · exact fun y yb t ht=>(tube y (bQ yb) t ht).2
    · exact fun x xa=>(tube x (aQ xa) s le_rfl).1
    · intro y yt
      let p:=T.symm (y,s)
      have ps:p∈T.source := T.map_target yt
      have eq:(p.1,s)=p := Prod.ext rfl (inv (y,s) yt).symm
      have m:=corresp p.1 (eq.symm ▸ ps)
      have out:T p=(y,s) := T.right_inv yt
      rw [eq,out] at m
      exact m.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_realized_slice_equivalence
