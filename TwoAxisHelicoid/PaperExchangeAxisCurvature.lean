import TwoAxisHelicoid.PaperRawBlowdownAxisSelection
import TwoAxisHelicoid.PaperStandardAxesFrame

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology
open scoped Topology Manifold ContDiff

/-- The half-turn about the bisector of the x1 and x3 axes. -/
def axisExchangeCoordinates (v : Fin 3→ℝ) : Fin 3→ℝ := ![v 2,-v 1,v 0]

def axisExchangeLinear : (Fin 3→ℝ) ≃L[ℝ] (Fin 3→ℝ) where
  toFun := axisExchangeCoordinates
  invFun := axisExchangeCoordinates
  left_inv := fun v => by ext j;fin_cases j <;> simp [axisExchangeCoordinates]
  right_inv := fun v => by ext j;fin_cases j <;> simp [axisExchangeCoordinates]
  map_add' := fun u v => by ext j;fin_cases j <;> simp [axisExchangeCoordinates,add_comm]
  map_smul' := fun t v => by ext j;fin_cases j <;> simp [axisExchangeCoordinates]
  continuous_toFun := by
    apply continuous_pi;intro j;fin_cases j
    · exact continuous_apply 2
    · exact (continuous_apply 1).neg
    · exact continuous_apply 0
  continuous_invFun := by
    apply continuous_pi;intro j;fin_cases j
    · exact continuous_apply 2
    · exact (continuous_apply 1).neg
    · exact continuous_apply 0

theorem axisExchange_dot (u v : Fin 3→ℝ) :
    axisExchangeLinear u ⬝ᵥ axisExchangeLinear v = u ⬝ᵥ v := by
  simp [axisExchangeLinear,axisExchangeCoordinates,dotProduct,Fin.sum_univ_three]
  ring

theorem axisExchange_cross (u v : Fin 3→ℝ) :
    axisExchangeLinear (u ⨯₃ v) = axisExchangeLinear u ⨯₃ axisExchangeLinear v := by
  ext j;fin_cases j <;> simp [axisExchangeLinear,axisExchangeCoordinates,crossProduct] <;> ring

def exchangeAxisFrame : HelicoidSpatialFrame := ⟨axisExchangeLinear,axisExchange_dot,0⟩

theorem exchangeAxis_position (s : PaperSurface) (q : s.carrier) :
    (s.transport exchangeAxisFrame).position q = axisExchangeLinear (s.position q) :=
  zero_add _

theorem exchangeAxis_curvature (s : PaperSurface) (q : s.carrier) :
    surfaceCurvatureScale (s.transport exchangeAxisFrame).position q = surfaceCurvatureScale s.position q := by
  have eq : (s.transport exchangeAxisFrame).position = axisExchangeLinear ∘ s.position :=
    funext (exchangeAxis_position s)
  rw [eq]
  exact chartCurvatureScale_orthogonal_orientation (s.regular_charts q)
    ((chartAt ℂ q).map_source (mem_chart_source ℂ q)) (s.minimal q)
    axisExchangeLinear axisExchange_dot axisExchange_cross

def exchangeAxisIsometry : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := fun x => coordinateToEuclidean (axisExchangeLinear (WithLp.ofLp x))
  invFun := fun x => coordinateToEuclidean (axisExchangeLinear.symm (WithLp.ofLp x))
  left_inv := fun x => by apply PiLp.ext;intro j;simp
  right_inv := fun x => by apply PiLp.ext;intro j;simp
  map_add' := fun x y => by apply PiLp.ext;intro j;simp [map_add]
  map_smul' := fun t x => by apply PiLp.ext;intro j;simp [map_smul]
  norm_map' := fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot]
    exact axisExchange_dot _ _

theorem exchangeAxis_scaled_position (s : PaperSurface) (t : ℝ) (q : s.carrier) :
    t • coordinateToEuclidean ((s.transport exchangeAxisFrame).position q) =
      exchangeAxisIsometry (t • coordinateToEuclidean (s.position q)) := by
  rw [map_smul,exchangeAxis_position]
  rfl

theorem exchangeAxis_first_line (x : E3) :
    x∈blowdownCoordinateLine 0 ↔ exchangeAxisIsometry x∈blowdownCoordinateLine 2 := by
  rw [blowdown_coordinate_line_names.1,blowdown_coordinate_line_names.2.2]
  have axis (t:ℝ) : exchangeAxisIsometry (coordinateToEuclidean ![t,0,0]) =
      coordinateToEuclidean ![0,0,t] := by
    change coordinateToEuclidean ![0,-(0:ℝ),t] = _
    rw [neg_zero]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,(axis u).symm⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,exchangeAxisIsometry.injective ((axis u).trans hu)⟩

theorem exchangeAxis_curvature_profile (s : PaperSurface) {a : ℕ→ℝ} (pos : ∀ n,0<a n)
    (h : HasCoordinateBlowdownCurvature s a 0) :
    HasCoordinateBlowdownCurvature (s.transport exchangeAxisFrame) a 2 := by
  let R := exchangeAxisIsometry
  have eq (n:ℕ) (p:s.carrier) :
      surfaceCurvatureScale (fun q => a n • (s.transport exchangeAxisFrame).position q) p =
      surfaceCurvatureScale (fun q => a n • s.position q) p := by
    calc
      _ = surfaceCurvatureScale (s.transport exchangeAxisFrame).position p/a n :=
        surface_curvature_under_raw_dilation (s.transport exchangeAxisFrame) (pos n) p
      _ = surfaceCurvatureScale s.position p/a n := congrArg (fun w:ℝ=>w/a n) (exchangeAxis_curvature s p)
      _ = _ := (surface_curvature_under_raw_dilation s (pos n) p).symm
  constructor
  · intro y hy U un B
    let x := R.symm y
    have xy : R x=y := R.apply_symm_apply y
    have line := (exchangeAxis_first_line x).mpr (xy ▸ hy)
    have q := h.1 x line (R ⁻¹' U) (R.continuous.continuousAt.preimage_mem_nhds (xy ▸ un)) B
    filter_upwards [q] with n ⟨p,hp,curv⟩
    exact ⟨p,exchangeAxis_scaled_position s (a n) p ▸ hp,(eq n p) ▸ curv⟩
  · intro y hy
    let x := R.symm y
    have xy : R x=y := R.apply_symm_apply y
    have nl : x∉blowdownCoordinateLine 0 := fun v => hy (xy ▸ (exchangeAxis_first_line x).mp v)
    obtain ⟨V,vn,B,bound⟩ := h.2 x nl
    refine ⟨R.symm ⁻¹' V,R.symm.continuous.continuousAt.preimage_mem_nhds vn,B,?_⟩
    filter_upwards [bound] with n hn
    intro p hp
    change R.symm (a n • coordinateToEuclidean ((s.transport exchangeAxisFrame).position p))∈V at hp
    have mapped : R.symm (a n • coordinateToEuclidean ((s.transport exchangeAxisFrame).position p)) =
        a n • coordinateToEuclidean (s.position p) :=
      (congrArg R.symm (exchangeAxis_scaled_position s (a n) p)).trans (R.symm_apply_apply _)
    exact (eq n p) ▸ hn p (mapped ▸ hp)

end TwoAxisHelicoid.Paper
