import TwoAxisHelicoid.PaperSpinTransverseProductDerivative
import Mathlib.Geometry.Manifold.LocalDiffeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold
variable {E H F H' X Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Z] [ChartedSpace H' Z]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}

theorem spin_diffeomorph_of_chart_neighborhood (e : OpenPartialHomeomorph X Z) {x:X} {f:X→Z}
    (src : x∈e.source) (eq : f =ᶠ[𝓝 x] e)
    (forward : ∀ᶠ w in 𝓝 x,ContMDiffAt I J ∞ e w)
    (backward : ∀ᶠ w in 𝓝 (e x),ContMDiffAt J I ∞ e.symm w) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  have pull := (e.continuousAt src).eventually backward
  obtain ⟨U,opInfo,uo,xU⟩ := eventually_nhds_iff.mp ((eq.and forward).and pull)
  let d:=e.restr U
  have source : d.source=e.source ∩ U := e.restr_source' U uo
  let j : PartialDiffeomorph I J X Z ∞ :=
    { d with
      contMDiffOn_toFun := by
        intro w hw
        exact (opInfo w ((source ▸ hw).2)).1.2.contMDiffWithinAt
      contMDiffOn_invFun := by
        intro w hw
        have ds := d.map_target hw
        have atPoint := (opInfo (d.symm w) ((source ▸ ds).2)).2
        have hit : e (d.symm w)=w := d.right_inv hw
        rw [hit] at atPoint
        exact atPoint.contMDiffWithinAt }
  refine ⟨j,source ▸ ⟨src,xU⟩,?_⟩
  intro w hw
  exact (opInfo w ((source ▸ hw).2)).1.1

theorem spin_compact_local_diffeomorphism_extends [T2Space Z] [Nonempty X] (f:X→Z)
    {S:Set X} (ck:IsCompact S) (inj:InjOn f S) (localD : IsLocalDiffeomorphOn I J ∞ f S) :
    ∃ d : PartialDiffeomorph I J X Z ∞,S⊆d.source ∧ (f:X→Z)=d := by
  obtain ⟨e,sub,equal⟩ := compact_injective_local_homeomorph_extends f S ck inj localD.isLocalHomeomorphOn
  let W := {x : X | IsLocalDiffeomorphAt I J ∞ f x}
  have openW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨d,src,eq⟩
    exact mem_of_superset (d.open_source.mem_nhds src) (fun w hw=>⟨d,hw,eq⟩)
  let b:=e.restr W
  have srcB : b.source=e.source ∩ W := e.restr_source' W openW
  have eqb : (f:X→Z)=b := equal
  have bs (x:X) (hx:x∈b.source) : ContMDiffAt I J ∞ b x :=
    eqb ▸ (show IsLocalDiffeomorphAt I J ∞ f x from (srcB ▸ hx).2).contMDiffAt
  have inv (z:Z) (hz:z∈b.target) : ContMDiffAt J I ∞ b.symm z := by
    let x := b.symm z
    have hx : x∈b.source := b.map_target hz
    obtain ⟨d,dx,agree⟩ := (show IsLocalDiffeomorphAt I J ∞ f x from (srcB ▸ hx).2)
    have point : d x=z := (agree dx).symm.trans ((congrFun eqb x).trans (b.right_inv hz))
    have target := d.map_source dx
    rw [point] at target
    have smooth := (d.contMDiffOn_invFun z target).contMDiffAt (d.open_target.mem_nhds target)
    apply smooth.congr_of_eventuallyEq
    have near : ∀ᶠ w in 𝓝 z,b.symm w∈d.source := (b.symm.continuousAt hz) (d.open_source.mem_nhds dx)
    filter_upwards [near,b.open_target.mem_nhds hz] with w dw bw
    exact ((congrArg d.invFun ((agree dw).symm.trans ((congrFun eqb _).trans (b.right_inv bw)))) ▸ (d.left_inv dw).symm)
  let j : PartialDiffeomorph I J X Z ∞ :=
    { b with contMDiffOn_toFun := fun x hx=>(bs x hx).contMDiffWithinAt
             contMDiffOn_invFun := fun z hz=>(inv z hz).contMDiffWithinAt }
  exact ⟨j,fun x hx=>srcB ▸ ⟨sub hx,localD ⟨x,hx⟩⟩,eqb⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_compact_local_diffeomorphism_extends
