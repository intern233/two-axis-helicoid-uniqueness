import TwoAxisHelicoid.PaperSpinHeightTransportParity
import TwoAxisHelicoid.PaperSpinSeparatedHeightTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Nonempty Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_separated_regular_slab_single_step {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
     {K L:Set Y} {a b:ℝ} (ck:IsCompact K) (cl:IsClosed L) (sep:Disjoint K L)
    (slab:f ⁻¹' Icc a b⊆K ∪ L) (reg:∀y∈K,spinSurfaceRegularAt f y) :
    ∃ δ:ℝ,0<δ ∧ ∀ (r s:ℝ),r∈Icc a b → r+s∈Icc a b → |s|<δ →
      ∀ (J : Type) [Fintype J] (u:J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u →
      (⋃ j,range (u j).curve.map)=K ∩ f ⁻¹' {r} → ∃ v:J→SpinEmbeddedCircle Y,
      spinEmbeddedFamilyApart v ∧ (⋃ j,range (v j).curve.map)=K ∩ f ⁻¹' {r+s} ∧
        ∀ j,(v j).curve.spinValue E μ sq=(u j).curve.spinValue E μ sq := by
  obtain ⟨T,δ,dp,tube,zero,moves⟩ := spin_separated_compact_height_translation sf ck cl sep reg
  have fix := fun p hp=>(moves p hp).1
  refine ⟨δ,dp,?_⟩
  intro r s hr hs small J inst u apart cover
  have level (j:J) (q:OrientationCircle) : (u j).curve.map q∈K ∧ f ((u j).curve.map q)=r := by
    have m : (u j).curve.map q∈⋃ k,range (u k).curve.map := mem_iUnion.mpr ⟨j,mem_range_self q⟩
    rwa [cover] at m
  have time {t:ℝ} (h : |t|≤|s|) : t∈Ioo (-δ) δ := abs_lt.mp (h.trans_lt small)
  have band (j:J) (q:OrientationCircle) (t:ℝ) (ht:|t|≤|s|) : ((u j).curve.map q,t)∈T.source :=
    (tube _ ⟨(level j q).1,time ht⟩).1.1
  let v (j:J) := spinTransportedEmbeddedCircle T fix (u j) s (fun q=>band j q s le_rfl)
  have spin (j:J) : (v j).curve.spinValue E μ sq=(u j).curve.spinValue E μ sq :=
    spin_value_invariant_under_height_translation E μ sq T fix (u j) s (fun q=>zero _ (level j q).1) (band j)
  have output (j:J) (q:OrientationCircle) : T ((u j).curve.map q,s)=((v j).curve.map q,s) :=
    Prod.ext rfl (fix _ (band j q s le_rfl))
  refine ⟨v,?_,?_,spin⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,rfl⟩ ⟨t,eq⟩
    have im : T ((u j).curve.map t,s)=T ((u i).curve.map q,s) := by rw [output,output,eq]
    have pre := T.toOpenPartialHomeomorph.injOn (band j t s le_rfl) (band i q s le_rfl) im
    exact Set.disjoint_left.mp (apart ne) (mem_range_self q) ⟨t,congrArg Prod.fst pre⟩
  · ext y
    constructor
    · rintro ⟨_,⟨j,rfl⟩,q,rfl⟩
      have h := (moves _ (band j q s le_rfl)).2
      rw [output,(level j q).2] at h
      have incl := slab (a:=(v j).curve.map q) (by change f ((v j).curve.map q)∈Icc a b;rw [h];exact hs)
      have avoids := (tube ((u j).curve.map q,s) ⟨(level j q).1,time le_rfl⟩).2.1
      rw [output] at avoids
      exact ⟨incl.resolve_right avoids,h⟩
    · rintro ⟨yk,ylev⟩
      change f y=r+s at ylev
      have ty : (y,s)∈T.target := (tube _ ⟨yk,time le_rfl⟩).1.2
      let p := T.symm (y,s)
      have ps : p∈T.source := T.map_target ty
      have eq : T p=(y,s) := T.right_inv ty
      obtain ⟨p2,pf⟩ := moves p ps
      rw [eq] at p2 pf
      change s=p.2 at p2
      change f y=f p.1+p.2 at pf
      have pl : f p.1=r := by linarith
      obtain ⟨j,q,hit⟩ := mem_iUnion.mp (show p.1∈⋃ j,range (u j).curve.map by rw [cover];exact ⟨(slab (a:=p.1) (by change f p.1∈Icc a b;rw [pl];exact hr)).resolve_right (tube _ ⟨yk,time le_rfl⟩).2.2,pl⟩)
      have same : ((u j).curve.map q,s)=p := Prod.ext hit p2
      exact mem_iUnion.mpr ⟨j,q,(congrArg Prod.fst ((output j q).symm.trans ((congrArg T same).trans eq)))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_separated_regular_slab_single_step
