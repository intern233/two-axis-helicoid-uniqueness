import TwoAxisHelicoid.PaperRegularLeafConormalData
import TwoAxisHelicoid.PaperTwoAxisFoliationRigidity
import TwoAxisHelicoid.PaperTwoLinesGeometry
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Matrix
open scoped Topology RealInnerProductSpace
/-- The original physical Schwarz rotation about the selected coordinate line. -/
def trueMaterialAxisHalfTurn (m:E3):E3 ≃ₗᵢ[ℝ] E3:=by
  classical exact if m=e1 then halfTurnX_E3 else halfTurnZ_E3

def cartesianTrueMaterialAxisHalfTurn (m:E3):RawSpatialCoordinates ≃L[ℝ] RawSpatialCoordinates:=by
  classical exact if m=e1 then halfTurnX_linEquiv else halfTurnZ_linEquiv

theorem true_axis_half_turn_acts_on_positions_and_conormal_cross_products
    {m:E3}(axis:m=e1 ∨ m=e3):
    let H:=trueMaterialAxisHalfTurn m
    let Q:=cartesianTrueMaterialAxisHalfTurn m
    H m=m ∧ Involutive H ∧ (∀y:E3, H y=(2*inner ℝ y m) • m-y) ∧
    (∀y:E3,surfaceCartesianEquiv (H y)=Q (surfaceCartesianEquiv y)) ∧
    (∀u v,Q (u ⨯₃ v)=Q u ⨯₃ Q v) :=by
  classical
  have separate:e3≠e1:=by intro eq;have h:=congrArg (fun z:E3=>z 0) eq;norm_num [e1,e3] at h
  intro H Q
  rcases axis with rfl|rfl
  · have h:H=halfTurnX_E3:=by simp [H,trueMaterialAxisHalfTurn]
    have q:Q=halfTurnX_linEquiv:=by simp [Q,cartesianTrueMaterialAxisHalfTurn]
    rw [h,q]
    refine ⟨?_,halfTurnX_E3_involutive,?_,fun _=>rfl,halfTurnX_linEquiv_cross⟩
    · apply PiLp.ext;intro k;fin_cases k <;> norm_num [e1,halfTurnX_E3,halfTurnX]
    · intro y
      have dot:inner ℝ y e1=y 0:=by simp [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three]
      rw [dot]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e1,halfTurnX_E3,halfTurnX]
      ring
  · have h:H=halfTurnZ_E3:=by simp [H,trueMaterialAxisHalfTurn,separate]
    have q:Q=halfTurnZ_linEquiv:=by simp [Q,cartesianTrueMaterialAxisHalfTurn,separate]
    rw [h,q]
    refine ⟨?_,halfTurnZ_E3_involutive,?_,fun _=>rfl,halfTurnZ_linEquiv_cross⟩
    · apply PiLp.ext;intro k;fin_cases k <;> norm_num [e3,halfTurnZ_E3,halfTurnZ]
    · intro y
      rw [inner_e3]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e3,halfTurnZ_E3,halfTurnZ]
      ring

/-- The connected horizontal slice through an axial point of an actual
invariant leaf is itself invariant under the half-turn. -/
theorem true_axial_half_turn_preserves_connected_height_section
    {m:E3}(axis:m=e1 ∨ m=e3){D:Set E3}
    (inv:trueMaterialAxisHalfTurn m '' D=D){t:ℝ}(hit:t • m∈D):
    let F:={y:E3|y∈D ∧ inner ℝ y m=inner ℝ (t • m) m}
    trueMaterialAxisHalfTurn m '' connectedComponentIn F (t • m)=connectedComponentIn F (t • m):=by
  let H:=trueMaterialAxisHalfTurn m
  have htrue:=true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis
  have fix:H (t • m)=t • m:=by rw [map_smul,htrue.1]
  intro F
  have move(y:E3)(ys:y∈F):H y∈F:=by
    refine ⟨inv ▸ mem_image_of_mem H ys.1,?_⟩
    exact ((congrArg (fun v=>inner ℝ (H y) v) htrue.1).symm.trans (H.inner_map_map ..)).trans ys.2
  have eq:H '' F=F:=by
    refine Subset.antisymm (image_subset_iff.mpr move) (fun y hy=>⟨H y,move y hy,htrue.2.1 y⟩)
  let K:=connectedComponentIn F (t • m)
  have kept:H '' K⊆K:=by
    have subset:=H.continuous.continuousOn.image_connectedComponentIn_subset (s:=F) (a:=t • m) ⟨hit,rfl⟩
    rwa [eq,fix] at subset
  refine Subset.antisymm kept (fun y hy=>⟨H y,kept (mem_image_of_mem H hy),htrue.2.1 y⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_axis_half_turn_acts_on_positions_and_conormal_cross_products
#print axioms TwoAxisHelicoid.Paper.true_axial_half_turn_preserves_connected_height_section
