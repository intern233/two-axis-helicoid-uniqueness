import TwoAxisHelicoid.PaperSpinRegularHeightTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Nonempty Y]

theorem spin_separated_compact_height_translation {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {K L:Set Y} (ck:IsCompact K) (cl:IsClosed L) (sep:Disjoint K L) (reg:∀ y∈K,spinSurfaceRegularAt f y) :
    ∃ (T : PartialDiffeomorph PI PI (Y × ℝ) (Y × ℝ) ∞) (δ:ℝ), 0<δ ∧
      (∀ p∈K ×ˢ Ioo (-δ) δ,p∈T.source ∩ T.target ∧ (T p).1∉L ∧ (T.symm p).1∉L) ∧
      (∀ y∈K,T (y,0)=(y,0)) ∧ ∀ p∈T.source,(T p).2=p.2 ∧ f (T p).1=f p.1+p.2 := by
  obtain ⟨T,d,dp,tube,zero,move⟩ := spin_compact_regular_height_translation sf ck reg
  let A : Set (Y×ℝ):=Prod.fst ⁻¹' Lᶜ
  have ao:IsOpen A := cl.isOpen_compl.preimage continuous_fst
  have op := (T.toOpenPartialHomeomorph.isOpen_inter_preimage ao).inter (T.symm.toOpenPartialHomeomorph.isOpen_inter_preimage ao)
  have core : K ×ˢ ({0}:Set ℝ) ⊆ (T.source ∩ T ⁻¹' A) ∩ (T.target ∩ T.symm ⁻¹' A) := by
    rintro ⟨x,t⟩ ⟨xk,rfl : t=0⟩
    have m:=tube (a:=(x,(0:ℝ))) ⟨xk,neg_lt_zero.mpr dp,dp⟩
    have back : T.symm (x,0)=(x,0) := (congrArg T.invFun (zero x xk).symm).trans (T.left_inv m.1)
    have xa : (x,(0:ℝ))∈A := Set.disjoint_left.mp sep xk
    exact ⟨⟨m.1,show T (x,0)∈A by rw [zero x xk]; exact xa⟩,⟨m.2,show T.symm (x,0)∈A by rw [back]; exact xa⟩⟩
  obtain ⟨_,V,_,vo,inc,zV,box⟩ := generalized_tube_lemma ck isCompact_singleton op core
  obtain ⟨δ,pos,near⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds (zV (mem_singleton _)))
  refine ⟨T,δ,pos,?_,zero,move⟩
  rintro ⟨x,t⟩ ⟨xk,ht⟩
  have m := box (a:=(x,t)) ⟨inc xk,near (by rw [mem_ball,Real.dist_eq,sub_zero];exact abs_lt.mpr ht)⟩
  exact ⟨⟨m.1.1,m.2.1⟩,m.1.2,m.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_separated_compact_height_translation
