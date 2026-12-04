import TwoAxisHelicoid.PaperFiniteSheetAmplitudeVectors
import TwoAxisHelicoid.PaperBufferedMaterialRanks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

theorem buffered_material_finite_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (D : ι→ℤ) : ∃ S:Finset ℤ, ∀ s∉S,bufferedMaterialAmplitude n D s=0 := by
  classical
  let f : (ι→Fin (n+1))→ℤ:=physicalWordRank D
  let p:=∑ i,D i
  refine ⟨(Finset.univ.image f).image (fun s=>s+p),?_⟩
  intro s off
  have h : s-p∉Finset.univ.image f := fun r=>off (Finset.mem_image.mpr ⟨s-p,r,by abel⟩)
  change physicalRankAmplitude f (s-p)=0
  simp [physicalRankAmplitude,rankMass_off Finset.univ f h]

/-- Compress all finitely supported integer translates to a single genuine
Euclidean space, with no truncation of any norm or derivative. -/
theorem finite_translated_weight_vectors {ι : Type*} [Fintype ι] (d : ι→ℤ) (w : ℤ→ℝ)
    {δ : ℝ} (positive : 0≤δ) (support : ∃ S:Finset ℤ, ∀ s∉S,w s=0)
    (unit : ∑' s:ℤ,w s^2=1) (drift : ∀ i, ∑' s:ℤ,(w s-w (s+d i))^2≤δ^2) :
    ∃ T : Finset ℤ, ∃ a : EuclideanSpace ℝ T, ∃ v : ι→EuclideanSpace ℝ T,
      (∀ s:T,a s=w s) ∧ (∀ i (s:T),v i s=w (s+d i)) ∧
      (∀ s∉T,w s=0 ∧ ∀ i,w (s+d i)=0) ∧
      ‖a‖=1 ∧ ∀ i,‖v i-a‖≤δ := by
  classical
  obtain ⟨S,off⟩:=support
  let T := S ∪ (Finset.univ.biUnion fun i:ι=>S.image (fun k=>k-d i))
  have outside (s:ℤ) (hs:s∉T):w s=0 ∧ ∀ i,w (s+d i)=0:=by
    constructor
    · exact off s (fun h=>hs (Finset.mem_union_left _ h))
    · intro i
      apply off
      intro active
      exact hs (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨s+d i,active,by omega⟩⟩))
  let a : EuclideanSpace ℝ T:=WithLp.toLp 2 (fun s:T=>w s)
  let v (i:ι):EuclideanSpace ℝ T:=WithLp.toLp 2 (fun s:T=>w (s+d i))
  refine ⟨T,a,v,fun _=>rfl,fun _ _=>rfl,outside,?_,?_⟩
  · rw [tsum_eq_sum (s:=T) (fun s h=>by simp [(outside s h).1])] at unit
    have eq : ‖a‖^2=1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_attach T (fun k=>(w k)^2)).trans unit
    nlinarith only [eq,norm_nonneg a]
  · intro i
    have bound:=drift i
    rw [tsum_eq_sum (s:=T) (fun s h=>by simp [(outside s h).1,(outside s h).2 i])] at bound
    apply (sq_le_sq₀ (norm_nonneg _) positive).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ s:T,(w (s+d i)-w s)^2)≤_
    calc
      _ = ∑ s:T,(w s-w (s+d i))^2 := Finset.sum_congr rfl (fun s _=>by ring)
      _ = ∑ s∈T,(w s-w (s+d i))^2 := Finset.sum_attach T (fun s:ℤ=>(w s-w (s+d i))^2)
      _ ≤ _ := bound

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.buffered_material_finite_support
#print axioms TwoAxisHelicoid.Paper.finite_translated_weight_vectors
