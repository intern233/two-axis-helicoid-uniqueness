import TwoAxisHelicoid.PaperSpinZeroDifferenceSection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter
open scoped Topology
variable {Y:Type} [TopologicalSpace Y]
variable (E F:Y→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]

def spinFiberRead (y:Y) := (trivializationAt ℂ E y).continuousLinearEquivAt ℂ y (mem_baseSet_trivializationAt ℂ E y)
def spinHomApply (a:Y→ℂ) (y:Y) : E y→ₗ[ℂ] F y :=
  (spinFiberRead F y).symm.toLinearMap.comp (a y • (spinFiberRead E y).toLinearMap)

theorem spinHomApply_read (a:Y→ℂ) (y:Y) (v:E y) :
    (spinFiberRead F y) (spinHomApply E F a y v)=a y * spinFiberRead E y v := by
  change (spinFiberRead F y) ((spinFiberRead F y).symm (_))=_
  exact (spinFiberRead F y).apply_symm_apply _

theorem spinHomApply_injective (a:Y→ℂ) (y:Y) (nz:a y≠0) : Injective (spinHomApply E F a y) := by
  intro x z h
  have e:=congrArg (spinFiberRead F y) h
  rw [spinHomApply_read,spinHomApply_read] at e
  exact (spinFiberRead E y).injective (mul_left_cancel₀ nz e)

def spinChangeScalar (y q:Y) := (trivializationAt ℂ E y).coordChangeL ℂ (trivializationAt ℂ E q) y 1

theorem spinChangeScalar_ne (y q:Y) : spinChangeScalar E y q≠0 :=
  (map_ne_zero_iff _ (ContinuousLinearEquiv.injective _)).mpr one_ne_zero

theorem spinRead_change (y q:Y) (hq:y∈(trivializationAt ℂ E q).baseSet) (v:E y) :
    ((trivializationAt ℂ E q) ⟨y,v⟩).2 = spinChangeScalar E y q*spinFiberRead E y v := by
  let e:=trivializationAt ℂ E y
  let k:=trivializationAt ℂ E q
  let z:=spinFiberRead E y v
  have h1 : e.symm y z=v:=e.symm_apply_apply_mk (mem_baseSet_trivializationAt ℂ E y) v
  have h2: e.coordChangeL ℂ k y z=(k ⟨y,v⟩).2 := by rw [e.coordChangeL_apply k ⟨mem_baseSet_trivializationAt ℂ E y,hq⟩,h1]
  rw [←h2]
  have h: e.coordChangeL ℂ k y z=z*e.coordChangeL ℂ k y 1 := by simpa [smul_eq_mul] using (e.coordChangeL ℂ k y).map_smul z (1:ℂ)
  exact h.trans (mul_comm ..)

theorem spinHomApply_section_continuous (a:Y→ℂ)
    (ca:Continuous (fun y=>(⟨y,a y⟩:Bundle.TotalSpace ℂ (spinHomVectorBundleCore E F).Fiber)))
    (s:∀ y,E y) (cs:Continuous (fun y=>(⟨y,s y⟩:Bundle.TotalSpace ℂ E))) :
    Continuous (fun y=>(⟨y,spinHomApply E F a y (s y)⟩:Bundle.TotalSpace ℂ F)) := by
  let Z:=spinHomVectorBundleCore E F
  apply continuous_iff_continuousAt.mpr
  intro q
  apply (FiberBundle.continuousAt_section ℂ q).mpr
  have ce:=(FiberBundle.continuousAt_section ℂ q).mp (cs.continuousAt (x:=q))
  let eH:=Z.localTriv q
  have cc : ContinuousAt (fun y=>(eH (⟨y,a y⟩:Bundle.TotalSpace ℂ Z.Fiber)).2) q := by
    have src : (⟨q,a q⟩:Bundle.TotalSpace ℂ Z.Fiber)∈eH.source := by
      change q∈Z.baseSet q
      exact ⟨mem_baseSet_trivializationAt ℂ E q,mem_baseSet_trivializationAt ℂ F q⟩
    have hh : ContinuousAt (fun y:Y=>eH (⟨y,a y⟩:Bundle.TotalSpace ℂ Z.Fiber)) q := (eH.continuousAt src).comp (f:=fun y:Y=>(⟨y,a y⟩:Bundle.TotalSpace ℂ Z.Fiber)) ca.continuousAt
    exact continuous_snd.continuousAt.comp hh
  refine (cc.mul ce).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt ℂ E q).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ E q),
    (trivializationAt ℂ F q).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ F q)] with y ey fy
  have hc : (eH (⟨y,a y⟩:Bundle.TotalSpace ℂ Z.Fiber)).2=spinChangeScalar F y q*(spinChangeScalar E y q)⁻¹*a y :=
    (congrArg Prod.snd (Z.localTriv_apply (i:=q) ⟨y,a y⟩)).trans rfl
  change ((trivializationAt ℂ F q) ⟨y,spinHomApply E F a y (s y)⟩).2=(eH (⟨y,a y⟩:Bundle.TotalSpace ℂ Z.Fiber)).2*((trivializationAt ℂ E q) ⟨y,s y⟩).2
  rw [spinRead_change F y q fy,spinHomApply_read,hc,spinRead_change E y q ey]
  field_simp [spinChangeScalar_ne E y q]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinHomApply_section_continuous
