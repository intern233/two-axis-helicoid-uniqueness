import TwoAxisHelicoid.GenericHeightInjectivity
import TwoAxisHelicoid.PullbackLocalHomeomorph
import TwoAxisHelicoid.Vendor.Plateau.Topology.LocalHomeomorph.Real

namespace TwoAxisHelicoid.Paper
open Set Topology Complex
open scoped Topology Manifold ContDiff

/-- The imaginary coordinate on a real-part slice of a local complex coordinate
is a local homeomorphism to the actual real line. The proof realizes the level
as the pullback of the vertical line. -/
theorem imaginary_coordinate_local_on_slice {M : Type*} [TopologicalSpace M]
    (Z : M → ℂ) (localZ : IsLocalHomeomorph Z) (c : ℝ) :
    IsLocalHomeomorph (fun p : (fun x => (Z x).re) ⁻¹' {c} => (Z p.1).im) := by
  let T := (fun x => (Z x).re) ⁻¹' {c}
  let line (t : ℝ) : ℂ := ⟨c,t⟩
  have continuousLine : Continuous line := by
    have eq : line = fun t : ℝ => (c:ℂ) + (t:ℂ)*I := by
      funext t
      apply Complex.ext <;> simp [line,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    rw [eq]
    exact continuous_const.add (continuous_ofReal.mul continuous_const)
  let e : T ≃ₜ CoverPullback line Z := {
    toFun := fun p => ⟨((Z p.1).im,p.1),Complex.ext (show c=(Z p.1).re from p.2.symm) rfl⟩
    invFun := fun p => ⟨p.1.2,(congrArg Complex.re p.2).symm⟩
    left_inv := fun _ => rfl
    right_inv := fun p => Subtype.ext (Prod.ext (congrArg Complex.im p.2).symm rfl)
    continuous_toFun := ((continuous_im.comp (localZ.continuous.comp continuous_subtype_val)).prodMk
      continuous_subtype_val).subtype_mk _
    continuous_invFun := continuous_subtype_val.snd.subtype_mk _ }
  exact (coverPullbackProjection_isLocalHomeomorph continuousLine localZ).comp e.isLocalHomeomorph

/-- On any one connected component of a regular height slice entirely within
the domain of the conjugate coordinate, that conjugate is globally injective. -/
theorem imaginary_injective_on_height_component {M : Type*} [TopologicalSpace M] [T2Space M]
    (Z : M → ℂ) (localZ : IsLocalHomeomorph Z) (c : ℝ) (p : (fun x => (Z x).re) ⁻¹' {c}) :
    InjOn (fun q : (fun x => (Z x).re) ⁻¹' {c} => (Z q.1).im) (connectedComponent p) := by
  let ψ := fun q : (fun x => (Z x).re) ⁻¹' {c} => (Z q.1).im
  have hψ : IsLocalHomeomorph ψ := imaginary_coordinate_local_on_slice Z localZ c
  have op := (regular_component_locally_path_connected p (fun y _ => by
    obtain ⟨e,ey,_⟩ := hψ y
    exact ⟨e,ey⟩)).1
  let K := connectedComponent p
  let _ : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  have loc : IsLocalHomeomorph (ψ ∘ (Subtype.val : K → _)) := hψ.comp op.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  intro x hx y hy eq
  exact congrArg Subtype.val (loc.injective_of_preconnected_real (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) eq)

/-- On an open complex end, connectedness of its regular height fibers and
the absence of height critical points give global univalence. The fiber
connectedness here is explicitly relative to the domain of the primitive. -/
theorem holomorphic_height_injective_of_connected_regular_end_fibers
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] (Z : M → ℂ) (localZ : IsLocalHomeomorph Z)
    (hol : ∀ x, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Z x)
    (noMax : ∀ x, ¬IsLocalMax (fun p => (Z p).re) x)
    (D : Set ℝ) (dense : Dense D)
    (fib : ∀ d∈D, IsPreconnected ((fun x => (Z x).re) ⁻¹' {d})) :
    Function.Injective Z := by
  apply (injOn_univ.mp ?_)
  apply holomorphic_height_injective_of_dense_slices isOpen_univ (fun x _ => hol x)
    (fun x _ => rfl) (fun x _ => noMax x) D dense
  intro d hd u hu v hv eq
  let T := (fun x => (Z x).re) ⁻¹' {d}
  let p : T := ⟨u,hu.2⟩
  let q : T := ⟨v,hv.2⟩
  let _ : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp (fib d hd)
  have loc := imaginary_coordinate_local_on_slice Z localZ d
  exact congrArg Subtype.val (loc.injective_of_preconnected_real (a₁:=p) (a₂:=q) (congrArg Complex.im eq))

end TwoAxisHelicoid.Paper
