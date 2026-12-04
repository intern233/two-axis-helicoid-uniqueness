import TwoAxisHelicoid.PaperSpinDbarBanachSections

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Bundle
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

omit [∀ b,AddCommGroup (E b)] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
private theorem spinDbarRead_support_coefficient_cont (i : P.points) (f : C(SpinDbarPatch P i,ℂ))
    (ext : Y → ℂ) (eq : ∀ x∈tsupport (P.weight i),∀ hx,ext x=f ⟨x,hx⟩) :
    ContinuousOn ext (tsupport (P.weight i)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert f.continuous using 1
  ext x
  exact eq x.val x.property x.property

omit [T2Space Y] [CompactSpace Y] in
theorem spinDbarRead_continuous (f : spinDbarBanachSections P) (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    ContinuousAt (spinDbarRead P f p) y := by
  classical
  obtain ⟨j,hj⟩ := spinDbarPatchInteriors_cover P y
  let K := tsupport (P.weight j)
  let ext (x : Y) : ℂ := if h : x ∈ K then f.val j ⟨x,h⟩ else 0
  have hc : ContinuousOn ext K := spinDbarRead_support_coefficient_cont P j (f.val j) ext
    (fun x hx _=>by simp [ext,K,hx])
  have hv := (hc y (interior_subset hj)).continuousAt (mem_interior_iff_mem_nhds.mp hj)
  have op : IsOpen (spinLocalChartDomain E p) := (chartAt ℂ p).open_source.inter (trivializationAt ℂ E p).open_baseSet
  apply ((spinDbarCoefficientTransition_continuousAt E p j.val y hp (P.inside j (interior_subset hj))).mul hv).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hp,mem_interior_iff_mem_nhds.mp hj] with x pdom xs
  change spinDbarRead P f p x = spinDbarCoefficientTransition E p j.val x*ext x
  rw [spinDbarRead_eq P f p x pdom j xs]
  simp [ext,show x∈K from xs]

/-- A uniformly compactly supported family in a real curve and line chart,
extended by the Dolbeault transition on that chart and by zero elsewhere. -/
def spinDbarPushCoeff {W : Type*} (p q : Y) (h : W → ℂ → ℂ) (w : W) (y : Y) : ℂ := by
  classical
  exact if y∈spinLocalChartDomain E p then
    spinDbarCoefficientTransition E q p y * h w ((chartAt ℂ p) y) else 0

variable {W : Type*} [TopologicalSpace W] (p : Y) (S : Set ℂ)
  (Sc : IsCompact S) (Sv : S ⊆ (chartAt ℂ p) '' spinLocalChartDomain E p)
  (h : C(W × ℂ,ℂ)) (hs : ∀ w z,z∉S → h (w,z)=0)

include Sc Sv hs in
omit [CompactSpace Y] in
private theorem spinDbarPushCoeff_joint (i : P.points) :
    Continuous (fun wy : W × SpinDbarPatch P i => spinDbarPushCoeff (E:=E) p i.val (fun w z=>h (w,z)) wy.1 wy.2.val) := by
  classical
  let c := chartAt ℂ p
  let T := c.symm '' S
  have tS : S ⊆ c.target := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Sv hz
    exact c.map_source hx.1
  have Tc : IsCompact T := Sc.image_of_continuousOn (c.continuousOn_symm.mono tS)
  have right (z : ℂ) (hz : z∈S) : c.symm z ∈ spinLocalChartDomain E p := by
    obtain ⟨x,hx,rfl⟩ := Sv hz
    rwa [c.left_inv hx.1]
  have Tcdom : T ⊆ spinLocalChartDomain E p := by
    rintro _ ⟨z,hz,rfl⟩
    exact right z hz
  apply continuous_iff_continuousAt.mpr
  intro wy
  let y := wy.2.val
  let pr := fun a : W × SpinDbarPatch P i=>a.2.val
  have pc : Continuous pr := continuous_subtype_val.comp continuous_snd
  by_cases hy : y∈spinLocalChartDomain E p
  · have tx := (spinDbarCoefficientTransition_continuousAt E i.val p y (P.inside i wy.2.property) hy).comp pc.continuousAt
    have xy := (c.continuousAt hy.1).comp (pc.continuousAt (x:=wy))
    have hr := h.continuous.continuousAt.comp ((continuous_fst.continuousAt).prodMk xy)
    apply (tx.mul hr).congr_of_eventuallyEq
    have op : IsOpen (spinLocalChartDomain E p) := c.open_source.inter (trivializationAt ℂ E p).open_baseSet
    filter_upwards [pc.continuousAt.tendsto.eventually (op.mem_nhds hy)] with a ha
    exact ite_eq_left (show a.2.val∈spinLocalChartDomain E p from ha)
  · have yt : y∉T := fun inside=>hy (Tcdom inside)
    apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [pc.continuousAt.tendsto.eventually (Tc.isClosed.isOpen_compl.mem_nhds yt)] with a ha
    unfold spinDbarPushCoeff
    split_ifs with up
    · have out : c a.2.val∉S := fun inside=> ha ⟨c a.2.val,inside,c.left_inv up.1⟩
      exact mul_eq_zero_of_right _ (hs a.1 _ out)
    · rfl

/-- A compact-chart family yields a norm-continuous family in the global
Banach space, with the exact coordinate formula on every compact target patch. -/
def spinDbarPushFamily : C(W,spinDbarBanachSections P) := by
  let f (i : P.points) : C(W,C(SpinDbarPatch P i,ℂ)) :=
    (⟨_,spinDbarPushCoeff_joint P p S Sc Sv h hs i⟩ : C(W × SpinDbarPatch P i,ℂ)).curry
  let array (w : W) : SpinDbarPatchArrays P := fun i=>f i w
  have compat (w : W) : array w ∈ spinDbarBanachSections P := by
    intro i j y hi hj
    change spinDbarPushCoeff (E:=E) p i.val (fun w z=>h (w,z)) w y =
      spinDbarCoefficientTransition E i.val j.val y * spinDbarPushCoeff (E:=E) p j.val (fun w z=>h (w,z)) w y
    unfold spinDbarPushCoeff
    split_ifs with inside
    · rw [←mul_assoc,spinDbarCoefficientTransition_comp E i.val j.val p y (P.inside i hi) (P.inside j hj) inside]
    · rw [mul_zero]
  exact ⟨fun w=>⟨array w,compat w⟩,(continuous_pi (fun i=>(f i).continuous)).subtype_mk _⟩

omit [CompactSpace Y] in
theorem spinDbarPushFamily_apply (w : W) (i : P.points) (y : SpinDbarPatch P i) :
    (spinDbarPushFamily P p S Sc Sv h hs w).val i y =
      spinDbarPushCoeff (E:=E) p i.val (fun w z=>h (w,z)) w y.val := rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarRead_continuous
#print axioms TwoAxisHelicoid.Paper.spinDbarPushFamily
