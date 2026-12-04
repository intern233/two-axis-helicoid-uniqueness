import TwoAxisHelicoid.PaperSpinHomEvaluation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle
open scoped Topology Manifold ContDiff
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
def spinCanonicalRead (y:Y) (w:SurfaceCotangentTotal (Y:=Y)) : ℂ :=
  (trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Y)) y w).2 1

theorem spinCanonicalRead_inj {y:Y} {p q:SurfaceCotangentTotal (Y:=Y)}
    (hp:p.1=y) (hq:q.1=y) (h:spinCanonicalRead y p=spinCanonicalRead y q) : p=q := by
  let k:=trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Y)) y
  have hk:=mem_baseSet_trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Y)) y
  have ps:p∈k.source:=k.mem_source.mpr (hp ▸ hk)
  have qs:q∈k.source:=k.mem_source.mpr (hq ▸ hk)
  apply k.injOn ps qs
  apply Prod.ext
  · exact (k.coe_fst ps).trans (hp.trans (hq.symm.trans (k.coe_fst qs).symm))
  · apply ContinuousLinearMap.ext_ring
    exact h

variable (E F:Y→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
    [∀ b,Module ℝ (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (ν:Bundle.TotalSpace ℂ F→SurfaceCotangentTotal (Y:=Y))
    (sq:IsSurfaceSpinSquare E μ) (tq:IsSurfaceSpinSquare F ν)

def spinUnitCoeff (y:Y) := spinCanonicalRead y (μ ⟨y,(trivializationAt ℂ E y).symm y 1⟩)

omit [∀ b,Module ℝ (E b)] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] in
include sq in
theorem spinCanonicalRead_square (y:Y) (v:E y) :
    spinCanonicalRead y (μ ⟨y,v⟩)=(spinFiberRead E y v)^2*spinUnitCoeff E μ y := by
  let e:=trivializationAt ℂ E y
  let k:=trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Y)) y
  let z:=spinFiberRead E y v
  have he:=mem_baseSet_trivializationAt ℂ E y
  have hk:=mem_baseSet_trivializationAt (ℂ→L[ℂ]ℂ) (SurfaceCanonicalFiber (Y:=Y)) y
  have hv : v=z • e.symm y 1 := by
    calc v=e.symm y z := (e.symm_apply_apply_mk he _).symm
         _=z • e.symm y 1 := by simpa [e.symmL_apply he] using (e.symmL ℂ y).map_smul z (1:ℂ)
  have hs : (show ℂ→L[ℂ]ℂ from (μ ⟨y,v⟩).2)=z^2 • (show ℂ→L[ℂ]ℂ from (μ ⟨y,e.symm y 1⟩).2) := by
    conv_lhs=>rw [hv]
    exact sq.2.1 y z _
  have hb1:=sq.1 (⟨y,v⟩:Bundle.TotalSpace ℂ E)
  have hb2:=sq.1 (⟨y,e.symm y 1⟩:Bundle.TotalSpace ℂ E)
  change (k (μ ⟨y,v⟩)).2 1=z^2*(k (μ ⟨y,e.symm y 1⟩)).2 1
  cases hm1:μ ⟨y,v⟩ with
  | mk b η=>
    cases hm2:μ ⟨y,e.symm y 1⟩ with
    | mk b' η'=>
      rw [hm1] at hb1 hs
      rw [hm2] at hb2 hs
      dsimp only at hb1 hb2 hs
      subst b b'
      have hη : η=z^2 • η':=hs
      rw [hη]
      exact congrArg (fun L : ℂ→L[ℂ]ℂ=>L 1) ((k.linear ℂ hk).map_smul (z^2) η')

omit [∀ b,Module ℝ (E b)] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] [∀ b,Module ℝ (F b)] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)] in
include sq tq in
theorem spinHomApply_square {a:Y→ℂ} (root:∀ y,spinHomQuadratic E F μ ν ⟨y,a y⟩=1)
    (y:Y) (v:E y) : a y≠0 ∧ ν ⟨y,spinHomApply E F a y v⟩=μ ⟨y,v⟩ := by
  have eq:spinUnitCoeff F ν y/spinUnitCoeff E μ y*(a y)^2=1:=root y
  have ne:spinUnitCoeff E μ y≠0:=by intro h; simp [h] at eq
  have nz:a y≠0:=by intro h; simp [h] at eq
  refine ⟨nz,spinCanonicalRead_inj (tq.1 _) (sq.1 _) ?_⟩
  rw [spinCanonicalRead_square F ν tq,spinCanonicalRead_square E μ sq,spinHomApply_read]
  field_simp [ne] at eq
  rw [mul_pow]
  linear_combination (norm:=ring) (spinFiberRead E y v)^2 * eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinHomApply_square
