import TwoAxisHelicoid.ConnectedConjugateSlices

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology

/-- The angle at which a continuously parametrized strictly turning sheet meets a
fixed height varies continuously, including along the unbounded sheet. -/
theorem continuous_twisting_level_angle {X : Type*} [TopologicalSpace X]
    {u : X × ℝ → ℝ} (hu : Continuous u) (mono : ∀ x, StrictMono (fun θ => u (x,θ)))
    (onto : ∀ x, Function.Surjective (fun θ => u (x,θ))) (c : ℝ) :
    ∃ θ : X → ℝ, Continuous θ ∧ ∀ x, u (x,θ x) = c := by
  choose θ eq using fun x => onto x c
  refine ⟨θ,?_,eq⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have atA : u (x,a) < c := (mono x ha).trans_eq (eq x)
    have e := (hu.comp (continuous_id.prodMk (continuous_const (y:=a)))).continuousAt (x:=x)
    filter_upwards [e.tendsto.eventually (Iio_mem_nhds atA)] with y hy
    exact (mono y).lt_iff_lt.mp ((show u (y,a) < c from hy).trans_eq (eq y).symm)
  · intro b hb
    have atB : c < u (x,b) := (eq x) ▸ mono x hb
    have e := (hu.comp (continuous_id.prodMk (continuous_const (y:=b)))).continuousAt (x:=x)
    filter_upwards [e.tendsto.eventually (Ioi_mem_nhds atB)] with y hy
    exact (mono y).lt_iff_lt.mp ((eq y).trans_lt (show c < u (y,b) from hy))

/-- If the actual real height on every angular line is strictly monotone and
has full range, the sheet's complex height coordinate is globally univalent. -/
theorem twisting_sheet_height_injective {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (Z : X × ℝ → ℂ) (loc : IsLocalHomeomorph Z)
    (mono : ∀ x, StrictMono (fun θ => (Z (x,θ)).re))
    (onto : ∀ x, Function.Surjective (fun θ => (Z (x,θ)).re)) : Function.Injective Z := by
  intro p q eq
  let c := (Z p).re
  let T := (fun x => (Z x).re) ⁻¹' {c}
  obtain ⟨θ,ct,same⟩ := continuous_twisting_level_angle (continuous_re.comp loc.continuous) mono onto c
  let j : X → T := fun x => ⟨(x,θ x),same x⟩
  have cj : Continuous j := (continuous_id.prodMk ct).subtype_mk _
  have sj : Function.Surjective j := by
    rintro ⟨⟨x,t⟩,ht⟩
    refine ⟨x,Subtype.ext (Prod.ext rfl ((mono x).injective ((same x).trans (show (Z (x,t)).re = c from ht).symm)))⟩
  let _ : ConnectedSpace T := sj.connectedSpace cj
  let px : T := ⟨p,rfl⟩
  let qx : T := ⟨q,(congrArg Complex.re eq).symm⟩
  have almost := (imaginary_coordinate_local_on_slice Z loc c).injective_of_preconnected_real
    (a₁:=px) (a₂:=qx) (congrArg Complex.im eq)
  exact congrArg Subtype.val almost

end TwoAxisHelicoid.Paper
