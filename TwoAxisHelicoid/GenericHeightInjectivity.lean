import TwoAxisHelicoid.RegularEndLevelContainment
import Mathlib.Analysis.Complex.OpenMapping

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology Manifold ContDiff

/-- The local open mapping property follows from holomorphicity and the absence
of a local maximum for the actual real coordinate. No regularity or local
univalence assumption is imposed on the complex height itself. -/
theorem holomorphic_height_image_mem_nhds {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] {U : Set M} (op : IsOpen U) {Z : M → ℂ} {h : M → ℝ}
    (hol : ∀ x∈U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Z x)
    (re : ∀ x∈U, h x=(Z x).re) (noMax : ∀ x∈U, ¬IsLocalMax h x)
    {x : M} (xu : x∈U) {V : Set M} (vh : V∈𝓝 x) : Z '' V∈𝓝 (Z x) := by
  let d := chartAt ℂ x
  have xs : x∈d.source := mem_chart_source ℂ x
  have xt := d.map_source xs
  let f := Z ∘ d.symm
  have val : f (d x)=Z x := congrArg Z (d.left_inv xs)
  have back : Tendsto d.symm (𝓝 (d x)) (𝓝 x) := by
    simpa only [d.left_inv xs] using (d.symm.continuousAt xt).tendsto
  have ha : AnalyticAt ℂ f (d x) :=
    ((show ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Z (d.symm (d x)) by rw [d.left_inv xs]; exact hol x xu).comp
      (d x) (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) xt)).contDiffAt.analyticAt
  rcases ha.eventually_constant_or_nhds_le_map_nhds with constant|openMap
  · exfalso
    apply noMax x xu
    filter_upwards [(d.continuousAt xs).eventually constant,d.open_source.mem_nhds xs,op.mem_nhds xu] with y eq ys yu
    change Z (d.symm (d y))=f (d x) at eq
    rw [d.left_inv ys,val] at eq
    exact ((re y yu).trans ((congrArg Complex.re eq).trans (re x xu).symm)).le
  · have inside : Z '' V∈map f (𝓝 (d x)) :=
      (back.eventually vh).mono fun w hw => ⟨d.symm w,hw,rfl⟩
    exact val ▸ openMap inside

/-- If a holomorphic height is injective on each slice in a dense set of real
heights, it is injective everywhere on the open end. The domain may have several
components. Disjoint neighborhoods of a hypothetical coincidence have overlapping
open complex images, hence contain a coincidence at a good height. -/
theorem holomorphic_height_injective_of_dense_slices {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] {U : Set M} (op : IsOpen U)
    {Z : M → ℂ} {h : M → ℝ} (hol : ∀ x∈U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Z x)
    (re : ∀ x∈U, h x=(Z x).re) (noMax : ∀ x∈U, ¬IsLocalMax h x)
    (D : Set ℝ) (dense : Dense D) (good : ∀ d∈D, InjOn Z (U∩h ⁻¹' {d})) : InjOn Z U := by
  intro x hx y hy coinc
  by_contra ne
  obtain ⟨A,B,ao,bo,xa,yb,disj⟩ := t2_separation ne
  have imgA := holomorphic_height_image_mem_nhds op hol re noMax hx ((op.inter ao).mem_nhds ⟨hx,xa⟩)
  have imgB := holomorphic_height_image_mem_nhds op hol re noMax hy ((op.inter bo).mem_nhds ⟨hy,yb⟩)
  rw [←coinc] at imgB
  let gate (t : ℝ) := (t:ℂ)+(Z x-((Z x).re:ℂ))
  have continuousGate : Continuous gate := continuous_ofReal.add continuous_const
  have current : gate (Z x).re=Z x := by dsimp [gate]; abel
  have realGate (t : ℝ) : (gate t).re=t := by simp [gate,Complex.add_re,Complex.sub_re]
  have neighborhood : gate ⁻¹' ((Z '' (U∩A))∩(Z '' (U∩B)))∈𝓝 (Z x).re :=
    continuousGate.continuousAt.eventually (current.symm ▸ inter_mem imgA imgB)
  obtain ⟨I,inside,io,ci⟩ := mem_nhds_iff.mp neighborhood
  obtain ⟨t,ht,ti⟩ := dense.exists_mem_open io ⟨_,ci⟩
  obtain ⟨⟨u,⟨uu,ua⟩,ue⟩,⟨v,⟨vu,vb⟩,ve⟩⟩ := inside ti
  have hu : h u=t := (re u uu).trans ((congrArg Complex.re ue).trans (realGate t))
  have hv : h v=t := (re v vu).trans ((congrArg Complex.re ve).trans (realGate t))
  have uv := good t ht (show u∈U∩h ⁻¹' {t} from ⟨uu,hu⟩) (show v∈U∩h ⁻¹' {t} from ⟨vu,hv⟩) (ue.trans ve.symm)
  exact Set.disjoint_left.mp disj ua (uv ▸ vb)

/-- On an open end of an actual paper surface in its harmonic conformal
parameterization, injectivity on regular *physical* heights implies injectivity
on every height. Neither a critical point exclusion nor a properness hypothesis
is built into this passage from regular to arbitrary levels. -/
theorem physical_complex_height_injective_of_regular_slices
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (s : PaperSurface) (j : M ≃ₜ s.carrier) (F : HelicoidSpatialFrame)
    {U : Set M} (op : IsOpen U) (Z : M → ℂ)
    (hol : ∀ x∈U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Z x)
    (re : ∀ x∈U, F.homeo (s.position (j x)) 2=(Z x).re)
    (slices : ∀ c : ℝ, IsRegularSpatialHeightValue (F.homeo ∘ s.position) c →
      InjOn Z (U∩(fun x : M => F.homeo (s.position (j x)) 2) ⁻¹' {c})) : InjOn Z U := by
  let h := fun x : M => F.homeo (s.position (j x)) 2
  have noMax (x : M) (_ : x∈U) : ¬IsLocalMax h x := by
    intro mx
    apply s.frame_height_no_local_max F (j x)
    have back : Tendsto j.symm (𝓝 (j x)) (𝓝 x) := by simpa using j.symm.continuous.continuousAt.tendsto (x:=j x)
    filter_upwards [back.eventually mx] with q hq
    simpa [h] using hq
  obtain ⟨D,count,regular⟩ := s.generic_ambient_regular_height F
  exact holomorphic_height_injective_of_dense_slices op hol re noMax Dᶜ (count.dense_compl ℝ)
    (fun d hd => slices d (regular d hd))

end TwoAxisHelicoid.Paper
