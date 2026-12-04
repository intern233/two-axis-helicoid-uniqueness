import TwoAxisHelicoid.PaperAnnularCollarIntersectionCut
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Algebra.GroupWithZero

/-! A locally invertible thickening of a compact embedded circle restricts to
one global embedded annulus, with a single positive normal scaling everywhere. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

theorem compact_injective_local_homeomorph_extends {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] (f : X→Y) (S : Set X) (compact : IsCompact S) (inj : InjOn f S) (localEquiv : IsLocalHomeomorphOn f S) :
    ∃ e : OpenPartialHomeomorph X Y,S⊆e.source ∧ (f: X→Y)=e := by
  let W : Set X := {x | ∃ e : OpenPartialHomeomorph X Y,x∈e.source ∧ (f: X→Y)=e}
  have op : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨e,xe,eq⟩
    exact mem_of_superset (e.open_source.mem_nhds xe) (fun y hy=>⟨e,hy,eq⟩)
  have loc (x : X) (m : x∈S) : ∃ U∈𝓝 x,InjOn f U := by
    obtain ⟨e,xe,eq⟩ := localEquiv x m
    exact ⟨e.source,e.open_source.mem_nhds xe,eq ▸ e.injOn⟩
  obtain ⟨V,nv,iv⟩ := inj.exists_mem_nhdsSet compact (fun _ m=>localEquiv.continuousAt m) loc
  obtain ⟨O,oO,sO,OV⟩ := mem_nhdsSet_iff_exists.mp nv
  let U := O∩W
  have ou : IsOpen U := oO.inter op
  have iu : InjOn f U := iv.mono (fun _ h=>OV h.1)
  have lf : IsLocalHomeomorphOn f U := fun _ m=>m.2
  have om : IsOpenMap (U.domRestrict f) := by
    rw [isOpenMap_iff_nhds_le]
    intro x
    obtain ⟨e,xe,eq⟩ := lf x x.property
    change 𝓝 (f x.val) ≤ map (f ∘ Subtype.val) (𝓝 x)
    rw [←map_map,ou.isOpenEmbedding_subtypeVal.map_nhds_eq,eq,e.map_nhds_eq xe]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict iu.toPartialEquiv lf.continuousOn om ou
  exact ⟨e,fun x m=>⟨sO m,localEquiv x m⟩,rfl⟩

theorem embedded_circle_collar_of_local_thickening {Y : Type} [TopologicalSpace Y] [T2Space Y] (u : C(OrientationCircle,Y))
    (inj : Function.Injective u) (F : OrientationCircle × ℝ→Y) (core : ∀ t,F (t,0)=u t)
    (loc : IsLocalHomeomorphOn F (univ ×ˢ ({0}:Set ℝ))) :
    ∃ (K : SpinAnnularCollar u) (δ : ℝ),0<δ ∧ ∀ p,K.chart p=F (p.1,δ*p.2) := by
  let S := (univ:Set OrientationCircle) ×ˢ ({0}:Set ℝ)
  have iS : InjOn F S := by
    rintro ⟨x,r⟩ ⟨_,hr⟩ ⟨y,s⟩ ⟨_,hs⟩ e
    change r=0 at hr
    change s=0 at hs
    subst r
    subst s
    rw [core,core] at e
    exact Prod.ext (inj e) rfl
  obtain ⟨e,inc,forms⟩ := compact_injective_local_homeomorph_extends F S
    (isCompact_univ.prod isCompact_singleton) iS loc
  obtain ⟨A,B,_,ob,all,zB,sub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton e.open_source inc
  have bz : (0:ℝ)∈B := zB (mem_singleton _)
  obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds bz)
  let δ := ε/2
  have pos : 0<δ := half_pos ep
  let H := (Homeomorph.refl OrientationCircle).prodCongr (Homeomorph.mulLeft₀ δ pos.ne')
  let g := H.toOpenPartialHomeomorph.trans e
  have gs : univ ×ˢ Icc (-1:ℝ) 1 ⊆ g.source := by
    rintro ⟨x,r⟩ ⟨_,hr⟩
    refine ⟨mem_univ _,sub ⟨all (mem_univ _),ball ?_⟩⟩
    change dist (δ*r) 0<ε
    rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos pos]
    have h := abs_le.mpr hr
    dsimp [δ]
    nlinarith [mul_le_mul_of_nonneg_left h ep.le]
  have same (p : OrientationCircle×ℝ) : g p=F (p.1,δ*p.2) := by
    change e (p.1,δ*p.2)=_
    rw [forms]
  have ctr (t : OrientationCircle) : g (t,0)=u t := by simpa only [same,mul_zero] using core t
  exact ⟨⟨g,gs,ctr⟩,δ,pos,same⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_circle_collar_of_local_thickening
