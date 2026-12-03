import TwoAxisHelicoid.AbelianIntegralDevelopment
import TwoAxisHelicoid.GenusOneCanonicalDivisor
import TwoAxisHelicoid.PaperSpinorBundleSection
import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding
import Mathlib.Geometry.Manifold.Complex

/-! Compact simply connected Riemann surfaces: primitives of true holomorphic differentials. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Every compatible holomorphic one-form on the coordinate discs of a compact simply
connected Riemann surface vanishes, by gluing primitives and the maximum principle. -/
theorem compact_simply_connected_coefficient_zero [CompactSpace Y] [SimplyConnectedSpace Y]
    (A : HolomorphicCoefficientDisks Y) (compat : A.compatibleOneForm) (p : Y) :
    A.coefficient p (chartAt ℂ p p) = 0 := by
  let _ : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let U := A.primitives.domain
  let f := fun i x => A.localIntegral i (chartAt ℂ i x)
  obtain ⟨F,hF⟩ := simply_connected_glue_local_primitives p U A.primitives.domain_isOpen id
    A.primitives.mem_domain f (fun i j x hx => A.primitive_overlap_germ compat hx)
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
    intro x
    have hx := A.primitives.mem_domain x
    have hchart : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ x) x :=
      (mdifferentiable_chart x).mdifferentiableAt hx.1
    have hg := (A.localIntegral_analyticAt x hx.2).differentiableAt.comp_mdifferentiableAt hchart
    apply (hg.add (mdifferentiableAt_const (c:=F x - f x x))).congr_of_eventuallyEq
    filter_upwards [hF x x hx] with y hy
    exact (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)
  obtain ⟨c,hc⟩ := hol.exists_eq_const_of_compactSpace
  let e := chartAt ℂ p
  let z := e p
  have hz : z ∈ e.target := e.map_source (mem_chart_source ℂ p)
  have hb := A.primitives.mem_domain p
  have constant : A.localIntegral p =ᶠ[𝓝 z] fun _ => A.localIntegral p z := by
    have hnear := (e.symm.continuousAt hz).tendsto.eventually
      (show ∀ᶠ y in 𝓝 (e.symm z), F y - f p y = F p - f p p from
        (e.left_inv (mem_chart_source ℂ p)).symm ▸ hF p p hb)
    filter_upwards [hnear,e.open_target.mem_nhds hz] with w hw hwt
    have he : e (e.symm w) = w := e.right_inv hwt
    have h := hw
    change F (e.symm w) - A.localIntegral p (e (e.symm w)) = F p - A.localIntegral p z at h
    rw [he,hc] at h
    exact sub_right_injective h
  have der := (A.localIntegral_hasDerivAt p hb.2).deriv
  exact der.symm.trans (constant.deriv_eq.trans (deriv_const _ _))

/-- The space of actual global holomorphic differentials in complex charts has only its zero
element on any compact simply connected Riemann surface. -/
theorem compact_simply_connected_holomorphic_forms_zero [CompactSpace Y] [SimplyConnectedSpace Y]
    (w : holomorphicCotangentSections Y) : w = 0 := by
  classical
  have disks (p : Y) : ∃ r : ℝ, 0 < r ∧ ball (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target :=
    Metric.mem_nhds_iff.mp ((chartAt ℂ p).open_target.mem_nhds
      ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))
  choose r hr inc using disks
  let A : HolomorphicCoefficientDisks Y := ⟨r,hr,inc,w.1,fun i z hz => w.2.1 i z (inc i hz)⟩
  have compat : A.compatibleOneForm := fun i j x hx => w.2.2.1 i j x ⟨hx.1.1,hx.2.1⟩
  apply Subtype.ext
  funext i z
  change w.1 i z = 0
  by_cases h : z ∈ (chartAt ℂ i).target
  · let x := (chartAt ℂ i).symm z
    have hx := (chartAt ℂ i).map_target h
    have eq := w.2.2.1 i x x ⟨hx,mem_chart_source ℂ x⟩
    have zero : w.1 x (chartAt ℂ x x) = 0 := compact_simply_connected_coefficient_zero A compat x
    have val : chartAt ℂ i x = z := (chartAt ℂ i).right_inv h
    simpa only [val,zero,zero_mul] using eq
  · exact w.2.2.2 i z h

/-- Convert a genuine holomorphic section of the cotangent line bundle to holomorphic chart
coefficients. Transition compatibility is proved using the actual tangent trivializations. -/
def nativeHolomorphicCotangentCoefficients
    (s : ContMDiffSection 𝓘(ℂ) (ℂ →L[ℂ] ℂ) ω (SurfaceCanonicalFiber (Y:=Y))) :
    holomorphicCotangentSections Y := by
  classical
  let e := fun i : Y => chartAt ℂ i
  let k := fun i : Y => trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y:=Y)) i
  let t := fun i : Y => trivializationAt ℂ (TangentSpace 𝓘(ℂ)) i
  let a := fun (i y : Y) => ((k i) ⟨y,s y⟩).2 (1 : ℂ)
  let w := fun (i : Y) (z : ℂ) => if z ∈ (e i).target then a i ((e i).symm z) else 0
  refine ⟨w,?_,?_,fun i z h => by simpa only [w,e,ite_eq_right_iff] using (fun bad => (h bad).elim)⟩
  · intro i z hz
    let y := (e i).symm z
    have hy : y ∈ (e i).source := (e i).map_target hz
    have hks : (⟨y,s y⟩ : SurfaceCotangentTotal (Y:=Y)) ∈ (k i).source :=
      (k i).mem_source.mpr ⟨hy,trivial⟩
    have hk : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (k i) ⟨y,s y⟩ := ((k i).contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
      ((k i).open_source.mem_nhds hks)
    have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (a i) y :=
      by
        have hcoeff : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ →L[ℂ] ℂ) ω (fun y => (k i ⟨y,s y⟩).2) y :=
          (hk.comp y (s.contMDiff y)).snd
        exact hcoeff.clm_apply contMDiffAt_const
    have hi := contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) i) hz
    apply ((ha.comp z hi).contDiffAt.analyticAt).congr
    filter_upwards [(e i).open_target.mem_nhds hz] with z' hz'
    simp [w,hz']
  · intro i j y hy
    have hi : y ∈ (e i).source := hy.1
    have hj : y ∈ (e j).source := hy.2
    change w i (e i y) = w j (e j y) * deriv (_ ∘ _) _
    dsimp only [w]
    rw [ite_eq_left_iff.mpr (fun bad => (bad ((e i).map_source hi)).elim),ite_eq_left_iff.mpr (fun bad => (bad ((e j).map_source hj)).elim),
      (e i).left_inv hi,(e j).left_inv hj]
    let v := (t i).symm y 1
    have hi1 : ((t i) ⟨y,v⟩).2 = 1 := congrArg Prod.snd ((t i).apply_mk_symm hi 1)
    have hjd : ((t j) ⟨y,v⟩).2 = deriv ((e j) ∘ (e i).symm) (e i y) := by
      rw [← (t i).coordChangeL_apply (R:=ℂ) (t j) ⟨hi,hj⟩ (1:ℂ)]
      apply (VectorBundleCore.trivializationAt_coordChange_eq (tangentBundleCore 𝓘(ℂ) Y) (b₀:=i) (b₁:=j) (b:=y) ⟨hi,hj⟩ (1:ℂ)).trans
      change fderivWithin ℂ ((e j) ∘ (e i).symm) (Set.range (id : ℂ → ℂ)) (e i y) 1 = _
      rw [Set.range_id, fderivWithin_univ]
      rfl
    have hi' := cotangent_tangent_triv_apply hi (s y) v
    have hj' := cotangent_tangent_triv_apply hj (s y) v
    change ((k i) ⟨y,s y⟩).2 (((t i) ⟨y,v⟩).2) = _ at hi'
    change ((k j) ⟨y,s y⟩).2 (((t j) ⟨y,v⟩).2) = _ at hj'
    rw [hi1] at hi'
    rw [hjd] at hj'
    have hlin := (((k j) ⟨y,s y⟩).2).map_smul (deriv ((e j) ∘ (e i).symm) (e i y)) (1:ℂ)
    simp only [smul_eq_mul,mul_one] at hlin
    dsimp only [a]
    simpa only [mul_comm] using hi'.trans (hj'.symm.trans hlin)

theorem compact_simply_connected_native_cotangent_zero [CompactSpace Y] [SimplyConnectedSpace Y]
    (s : ContMDiffSection 𝓘(ℂ) (ℂ →L[ℂ] ℂ) ω (SurfaceCanonicalFiber (Y:=Y))) (x : Y) :
    s x = 0 := by
  classical
  let w := nativeHolomorphicCotangentCoefficients s
  have hw : w = 0 := compact_simply_connected_holomorphic_forms_zero w
  let e := chartAt ℂ x
  let k := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y:=Y)) x
  let A := k.continuousLinearEquivAt ℂ x (mem_baseSet_trivializationAt _ _ x)
  have val := congrArg (fun q : holomorphicCotangentSections Y => q.1 x (e x)) hw
  change (if e x ∈ e.target then (k ⟨e.symm (e x), s (e.symm (e x))⟩).2 1 else 0) = 0 at val
  have hx : x ∈ e.source := mem_chart_source ℂ x
  rw [ite_eq_left_iff.mpr (fun bad => (bad (e.map_source hx)).elim),e.left_inv hx] at val
  apply A.injective
  rw [map_zero]
  apply complexCovectorCoefficientEquiv.injective
  exact val.trans (map_zero complexCovectorCoefficientEquiv).symm

/-- Every holomorphic spinor on a compact simply connected Riemann surface vanishes. The
vanishing is proved pointwise before taking the dimension of the true holomorphic sections. -/
theorem compact_simply_connected_spin_sections
    [CompactSpace Y] [SimplyConnectedSpace Y] (E : Y → Type*)
    [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (ha : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ) :
    (∀ s : ContMDiffSection 𝓘(ℂ) ℂ ω E, s = 0) ∧
    Module.finrank ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E) = 0 := by
  let μf : ∀ b,E b → SurfaceCanonicalFiber b := fun b v => (μ ⟨b,v⟩).2
  have surj : ∀ b,Function.Surjective (μf b) := by
    intro b η
    obtain ⟨q,hq⟩ := hμ.2.2.1 ⟨b,η⟩
    have base : q.1 = b := (hμ.1 q).symm.trans (congrArg Bundle.TotalSpace.proj hq)
    cases q with
    | mk c v =>
      dsimp only at base
      subst c
      exact ⟨v,congrArg (fun z : SurfaceCotangentTotal (Y:=Y) => (show ℂ →L[ℂ] ℂ from z.2)) hq⟩
  have van (s : ContMDiffSection 𝓘(ℂ) ℂ ω E) : s = 0 := by
    let η : ContMDiffSection 𝓘(ℂ) (ℂ →L[ℂ] ℂ) ω (SurfaceCanonicalFiber (Y:=Y)) :=
      ⟨fun y => μf y (s y), by
        apply (ha.comp s.contMDiff).congr
        intro y
        exact Bundle.TotalSpace.ext (hμ.1 ⟨y,s y⟩).symm (heq_of_eq rfl)⟩
    ext y
    have hz : μf y (s y) = 0 := compact_simply_connected_native_cotangent_zero η y
    by_contra hs
    exact quadraticModelFiber_ne_zero complexCovectorCoefficientEquiv E
      (SurfaceCanonicalFiber (Y:=Y)) μf hμ.2.1 surj y hs hz
  refine ⟨van,?_⟩
  let _ : Subsingleton (ContMDiffSection 𝓘(ℂ) ℂ ω E) := ⟨fun a b => (van a).trans (van b).symm⟩
  exact Module.finrank_zero_of_subsingleton

end TwoAxisHelicoid.Paper
