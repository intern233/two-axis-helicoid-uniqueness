import TwoAxisHelicoid.PaperActualFirstConnectingSphereHasRadialHighCurvatureMark
import TwoAxisHelicoid.PaperDeepNoncoreRadiusSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- Nearest deep material marks collapse to the origin, but first connect to
the genus core at exactly unit normalized radius. The actual attachment
marks are radial and retain uniformly positive curvature. -/
structure PhysicalFirstMergerSequence (s:PaperSurface)(core:s.carrier)(a:ℕ→ℝ) where
  positive:∀i,0<a i
  shrinks:Tendsto a atTop (𝓝 0)
  point:ℕ→s.carrier
  attach:ℕ→s.carrier
  escapes:Tendsto (fun i=>‖coordinateToEuclidean (s.position (point i))‖) atTop atTop
  collapsed:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (point i))) atTop (𝓝 0)
  exactOpen:∀i b,point i∈connectedComponentIn ((fun w=>a i • coordinateToEuclidean (s.position w)) ⁻¹' ball 0 b) core ↔ 1<b
  joinedClosed:∀i,point i∈connectedComponentIn ((fun w=>a i • coordinateToEuclidean (s.position w)) ⁻¹' closedBall 0 1) core
  unit:∀i,‖a i • coordinateToEuclidean (s.position (attach i))‖=1
  atBoundary:∀i,let Y:=fun w=>a i • coordinateToEuclidean (s.position w)
    attach i∈closure (connectedComponentIn (Y ⁻¹' ball 0 1) core) ∧
      attach i∈closure ((Y ⁻¹' closedBall 0 1)\closure (connectedComponentIn (Y ⁻¹' ball 0 1) core))
  curvature:∀i,(1/2:ℝ)*a i<surfaceCurvatureScale s.position (attach i)
  radial:∀i N,IsGeometricUnitNormalField s.image N→let x:=coordinateToEuclidean (s.position (attach i))
    N x=a i • x ∨ N x= -(a i • x)

theorem original_core_access_or_normalized_first_reconnection_at_exact_unit_sphere
    (s:PaperSurface)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃a:ℕ→ℝ,Nonempty (PhysicalFirstMergerSequence s core a):=by
  intro X
  rcases original_core_connectivity_or_deep_radial_minima s core with yes|⟨R,p,rp,rg,miss,escape,ratio,_,_⟩
  · exact Or.inl yes
  right
  obtain ⟨k,large⟩:=eventually_atTop.mp ((rg.eventually_gt_atTop ‖X core‖).and (ratio.eventually_lt_const zero_lt_one))
  let f:=fun i:ℕ=>i+k
  have inc:Tendsto f atTop atTop:=tendsto_atTop_mono (fun _=>Nat.le_add_right _ _) tendsto_id
  have spec(i:ℕ):=large (f i) (Nat.le_add_left k i)
  let q:=p ∘ f
  have rows(i:ℕ):=true_first_connecting_sphere_has_radial_normal_and_curvature_lower_bound s core (q i) (R (f i)) (rp _)
    (spec i).1 ((div_lt_one (rp _)).mp (spec i).2) (miss _)
  choose c big cut closed o level lower upper high radial using rows
  have cp(i:ℕ):0<c i:=(rp _).trans_le (big i)
  have cg:Tendsto c atTop atTop:=tendsto_atTop_mono big (rg.comp inc)
  let a:=fun i=>(c i)⁻¹
  have ap(i):0<a i:=inv_pos.mpr (cp i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp cg
  have rc:Tendsto (fun i=>‖X (q i)‖/c i) atTop (𝓝 0):=squeeze_zero
    (fun i=>div_nonneg (norm_nonneg _) (cp i).le)
    (fun i=>div_le_div_of_nonneg_left (norm_nonneg _) (rp _) (big i)) (ratio.comp inc)
  have collapse:Tendsto (fun i=>a i • X (q i)) atTop (𝓝 0):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_zero_right,norm_smul,Real.norm_of_nonneg (ap _).le,a,←div_eq_inv_mul] using rc
  have op(i:ℕ)(b:ℝ):(fun w=>a i • X w) ⁻¹' ball 0 b=X ⁻¹' ball 0 (b*c i):=by
    ext w
    change a i • X w∈ball 0 b ↔ X w∈ball 0 (b*c i)
    rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (ap i).le,show a i=(c i)⁻¹ from rfl,←div_eq_inv_mul]
    exact div_lt_iff₀ (cp i)
  have cl(i:ℕ):(fun w=>a i • X w) ⁻¹' closedBall 0 1=X ⁻¹' closedBall 0 (c i):=by
    ext w
    change a i • X w∈closedBall 0 1 ↔ X w∈closedBall 0 (c i)
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (ap i).le,show a i=(c i)⁻¹ from rfl,←div_eq_inv_mul]
    exact div_le_one (cp i)
  refine ⟨a,⟨⟨ap,sh,q,o,escape.comp inc,collapse,?_,?_,?_,?_,?_,radial⟩⟩⟩
  · intro i b
    change q i∈connectedComponentIn ((fun w=>a i • X w) ⁻¹' ball 0 b) core ↔ 1<b
    rw [op,cut]
    constructor <;> intro h
    · by_contra! wrong
      exact h.not_ge (by simpa only [one_mul] using mul_le_mul_of_nonneg_right wrong (cp i).le)
    · simpa only [one_mul] using mul_lt_mul_of_pos_right h (cp i)
  · intro i
    change q i∈connectedComponentIn ((fun w=>a i • X w) ⁻¹' closedBall 0 1) core
    rw [cl];exact closed i
  · intro i
    change ‖a i • X (o i)‖=1
    rw [norm_smul,Real.norm_of_nonneg (ap i).le,level];exact inv_mul_cancel₀ (cp i).ne'
  · intro i Y
    change o i∈closure (connectedComponentIn ((fun w=>a i • X w) ⁻¹' ball 0 1) core) ∧
      o i∈closure (((fun w=>a i • X w) ⁻¹' closedBall 0 1)\closure (connectedComponentIn ((fun w=>a i • X w) ⁻¹' ball 0 1) core))
    rw [op,cl,one_mul];exact ⟨lower i,upper i⟩
  · intro i
    change 1/2*(c i)⁻¹<_
    rw [←div_eq_mul_inv,div_lt_iff₀ (cp i),mul_comm (surfaceCurvatureScale _ _)]
    exact high i
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_access_or_normalized_first_reconnection_at_exact_unit_sphere

