import TwoAxisHelicoid.PaperNoSameRadiusLocalMinimaNearActualNonminimalContact
import TwoAxisHelicoid.PaperCoreOrNormalizedFirstMergerAcrossTheExactUnitSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology

/-- Without other same-level local minima, the outside of a first attached
core is reached through the strictly lower sublevel in every neighborhood. -/
theorem strictly_lower_outside_material_reaches_an_attachment
    {M:Type*}[TopologicalSpace M](ρ:M→ℝ)(core o:M)
    (innerSide:o∈closure (connectedComponentIn {w|ρ w<ρ o} core))
    (outerSide:o∈closure ({w|ρ w≤ρ o}\closure (connectedComponentIn {w|ρ w<ρ o} core)))
    (noEqualMin:¬IsLocalMin ρ o→∀ᶠ w in 𝓝 o,ρ w=ρ o→¬IsLocalMin ρ w):
    o∈closure ({w|ρ w<ρ o}\closure (connectedComponentIn {w|ρ w<ρ o} core)):=by
  let U:Set M:={w|ρ w<ρ o}
  let C:=connectedComponentIn U core
  let V:=U\closure C
  have no:¬IsLocalMin ρ o:=by
    intro minimum
    obtain ⟨w,inside,bound⟩:=((mem_closure_iff_frequently.mp innerSide).and_eventually minimum).exists
    exact (show ρ w<ρ o from connectedComponentIn_subset U core inside).not_ge bound
  by_contra absent
  have avoid:∀ᶠ w in 𝓝 o,w∉closure V:=isClosed_closure.isOpen_compl.mem_nhds absent
  obtain ⟨w,⟨low,off⟩,skips,regular⟩:=((mem_closure_iff_frequently.mp outerSide).and_eventually (avoid.and (noEqualMin no))).exists
  have below:¬ρ w<ρ o:=fun h=>skips (subset_closure (show w∈V from ⟨h,off⟩))
  have atLevel:ρ w=ρ o:=le_antisymm low (le_of_not_gt below)
  apply regular atLevel
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds skips,isClosed_closure.isOpen_compl.mem_nhds off] with v nv outside
  change ρ w≤ρ v
  rw [atLevel]
  exact le_of_not_gt (fun h=>nv (subset_closure (show v∈V from ⟨h,outside⟩)))

/-- Each original first reconnection mark lies in the closure of both
sides of the strictly subcritical physical ball. The second side consists
of genuine interior material, also when the radial Hessian is degenerate. -/
theorem PhysicalFirstMergerSequence.genuine_lower_material_on_both_sides_of_attachment
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a)(i:ℕ):
    let Y:=fun w=>a i • coordinateToEuclidean (s.position w)
    let U:=Y ⁻¹' ball (0:E3) 1
    let C:=connectedComponentIn U core
    D.attach i∈closure C ∧ D.attach i∈closure (U\closure C):=by
  intro Y U C
  let ρ:=fun w:s.carrier=>‖coordinateToEuclidean (s.position w)‖
  let σ:=fun w:s.carrier=>‖Y w‖
  have key(w:s.carrier):σ w=a i*ρ w:=by change ‖a i • coordinateToEuclidean (s.position w)‖=_;rw [norm_smul,Real.norm_of_nonneg (D.positive i).le]
  have compare(x y:s.carrier):σ x≤σ y↔ρ x≤ρ y:=by rw [key,key];exact mul_le_mul_iff_right₀ (D.positive i)
  have same(x y:s.carrier):σ x=σ y↔ρ x=ρ y:=by rw [key,key];exact mul_right_inj' (D.positive i).ne'
  have mins(w:s.carrier):IsLocalMin σ w↔IsLocalMin ρ w:=by
    constructor <;> intro h
    · exact h.mono fun v hv=>(compare w v).mp hv
    · exact h.mono fun v hv=>(compare w v).mpr hv
  have mm:¬IsLocalMin σ (D.attach i)→∀ᶠ w in 𝓝 (D.attach i),σ w=σ (D.attach i)→¬IsLocalMin σ w:=by
    intro no
    filter_upwards [s.no_equal_radius_local_minima_near_nonminimal_contact (D.attach i) (fun h=>no ((mins _).mpr h))] with w keep eq localMin
    exact keep ((same _ _).mp eq) ((mins _).mp localMin)
  have op:{q|σ q<σ (D.attach i)}=U:=by
    ext q
    change σ q<σ (D.attach i)↔Y q∈ball 0 1
    rw [mem_ball_zero_iff,show σ (D.attach i)=1 from D.unit i]
  have cl:{q|σ q≤σ (D.attach i)}=Y ⁻¹' closedBall 0 1:=by
    ext q
    change σ q≤σ (D.attach i)↔Y q∈closedBall 0 1
    rw [mem_closedBall_zero_iff,show σ (D.attach i)=1 from D.unit i]
  have lower: D.attach i∈closure C:=(D.atBoundary i).1
  refine ⟨lower,?_⟩
  have out: D.attach i∈closure ((Y ⁻¹' closedBall (0:E3) 1)\closure C):=(D.atBoundary i).2
  have up:=strictly_lower_outside_material_reaches_an_attachment σ core (D.attach i) (op.symm ▸ lower) (by rw [op,cl];exact out) mm
  rwa [op] at up
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.strictly_lower_outside_material_reaches_an_attachment
#print axioms TwoAxisHelicoid.Paper.PhysicalFirstMergerSequence.genuine_lower_material_on_both_sides_of_attachment

