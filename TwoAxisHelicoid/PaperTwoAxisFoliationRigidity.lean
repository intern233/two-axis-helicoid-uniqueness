import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
import Mathlib.Analysis.Convex.Topology

/-!
# Two-Axis Blowdown Leaf Equivariance, Axis Tangency, and Complete Foliation Rigidity

This lightweight module (zero `TraceData` imports) combines `TwoAxisHelicoid.PaperTwoAxisBlowdownStructure`
and `TwoAxisHelicoid.PaperBlowdownLaminationLeaves` to establish the full equivariant lamination structure
for blowdowns of any raw normalized two-axis `PaperSurface`:

1. **Half-turn equivariance of tangent planes, normal projections, and global leaves**
   (`two_axis_blowdown_halfTurn_tangentPlane`, `two_axis_blowdown_halfTurn_leaf`):
   both Schwarz half-turns `halfTurnX_E3` (`R₁`) and `halfTurnZ_E3` (`R₃`) map regular limit
   patches to regular limit patches at the same ultrafilter, hence act as exact automorphisms of
   `A.tangentPlane` and `A.leaf`.
2. **Automatic discrete normal classification for parallel blowdowns**
   (`two_axis_blowdown_constant_normal_discrete`): if `L \ S` is nonempty and has constant
   unoriented normal `n₀` (`‖n₀‖ = 1`), then `n₀ ∈ {±e₁, ±e₂, ±e₃}` automatically.
3. **Axis tangency at regular points & automatic singular-axis inclusion**
   (`two_axis_blowdown_vertical_axis_tangent_in_regular`,
   `two_axis_blowdown_horizontal_axis_tangent_in_regular`,
   `two_axis_horizontal_foliation_forces_x3Axis_subset_S`,
   `two_axis_x1_foliation_forces_x1Axis_subset_S`):
   at every regular blowdown point `x = (0, 0, t) ∈ x3Axis \ S`, the vertical direction
   `![0, 0, 1]` lies in `A.tangentPlane x` (and symmetrically `![1, 0, 0] ∈ A.tangentPlane x` on
   `x1Axis \ S`). Consequently, if `L \ S` has horizontal tangent planes (`n₀ = ±e₃`), then
   `x3Axis ⊆ S` **automatically** (and symmetrically `x1Axis ⊆ S` when `n₀ = ±e₁`).
4. **Complete punctured-plane foliation rigidity**
   (`two_axis_horizontal_foliation_complete_rigidity`,
   `two_axis_x1_foliation_complete_rigidity`):
   if `L \ S` has horizontal tangent planes (`n₀ = ±e₃`), `S` meets each horizontal plane in at
   most one point, and each leaf is relatively closed in `{x₂ = c} \ S`, then **automatically**
   `S = x3Axis` AND every leaf `A.leaf x` (`x ∈ L \ x3Axis`) equals the ENTIRE punctured
   horizontal plane `{y : E3 | y 2 = x 2} \ x3Axis` (symmetrically for `n₀ = ±e₁` and `x1Axis`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Half-Turn Patch Pushforward, Tangent Equivariance & Leaf Automorphisms -/

private def pushPatchHalfTurn (s : PaperSurface) (a : ℕ → ℝ) (l : Ultrafilter ℕ) (L : Set E3)
    (h : s.carrier ≃ₜ s.carrier) (Llin : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (RE : E3 ≃ₗᵢ[ℝ] E3)
    (horth : ∀ u v, Llin u ⬝ᵥ Llin v = u ⬝ᵥ v)
    (hmove : ∀ q, s.position (h q) = Llin (s.position q))
    (hRE_coord : ∀ v, RE (coordinateToEuclidean v) = coordinateToEuclidean (Llin v))
    (hL_inv : ∀ y, RE y ∈ L ↔ y ∈ L)
    {x : E3} (P : ActualRegularLimitPatch s a l L x) :
    ActualRegularLimitPatch s a l L (RE x) where
  parameter := fun n z => h (P.parameter n z)
  position := fun z => Llin (P.position z)
  center := by rw [← hRE_coord, P.center]
  analytic := fun z hz => Llin.analyticAt _ |>.comp (P.analytic z hz)
  harmonic := fun z hz => (P.harmonic z hz).comp_CLM Llin.toContinuousLinearMap
  conformal := by
    intro z hz
    have hdiff := (P.analytic z hz).differentiableAt
    have hfd : fderiv ℝ (Llin ∘ P.position) z =
        Llin.toContinuousLinearMap.comp (fderiv ℝ P.position z) :=
      (Llin.toContinuousLinearMap.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    change ConformalCoordinateDerivatives (Llin ∘ P.position) z
    rw [conformalCoordinateDerivatives_iff_dot (Llin.differentiableAt.comp z hdiff), hfd]
    obtain ⟨heq, horthP⟩ := (conformalCoordinateDerivatives_iff_dot hdiff).mp (P.conformal z hz)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, horth]
    exact ⟨heq, horthP⟩
  regular := by
    intro z hz
    have hdiff := (P.analytic z hz).differentiableAt
    have hfd : fderiv ℝ (Llin ∘ P.position) z =
        Llin.toContinuousLinearMap.comp (fderiv ℝ P.position z) :=
      (Llin.toContinuousLinearMap.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    change Injective (fderiv ℝ (Llin ∘ P.position) z)
    rw [hfd]
    exact Llin.injective.comp (P.regular z hz)
  in_limit := fun z hz => by
    rw [← hRE_coord, hL_inv]
    exact P.in_limit z hz
  differentiable := fun n z hz => by
    have heq : (fun w => a n • s.position (h (P.parameter n w))) =
        fun w => Llin (a n • s.position (P.parameter n w)) := by
      ext w j; rw [hmove, map_smul]
    rw [heq]
    exact Llin.differentiableAt.comp z (P.differentiable n z hz)
  values := by
    have heq : (fun n z => a n • s.position (h (P.parameter n z))) =
        fun n z => Llin (a n • s.position (P.parameter n z)) := by
      ext n z j; rw [hmove, map_smul]
    rw [heq]
    exact Llin.toContinuousLinearMap.uniformContinuous.comp_tendstoLocallyUniformlyOn P.values
  derivatives := by
    let postComp : (ℂ →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] (ℂ →L[ℝ] (Fin 3 → ℝ)) :=
      ContinuousLinearMap.compL ℝ ℂ (Fin 3 → ℝ) (Fin 3 → ℝ) Llin.toContinuousLinearMap
    have hlim := postComp.uniformContinuous.comp_tendstoLocallyUniformlyOn P.derivatives
    have hcongr_left : TendstoLocallyUniformlyOn
        (fun n z => fderiv ℝ (fun w => a n • s.position (h (P.parameter n w))) z)
        (fun z => postComp (fderiv ℝ P.position z)) (l : Filter ℕ) (ball 0 (1 / 4096)) := by
      refine hlim.congr (fun n z hz => ?_)
      have hfn : (fun w => a n • s.position (h (P.parameter n w))) =
          Llin.toContinuousLinearMap ∘ (fun w => a n • s.position (P.parameter n w)) := by
        ext w j; change (a n • s.position (h (P.parameter n w))) j = Llin (a n • s.position (P.parameter n w)) j
        rw [hmove, map_smul]
      change postComp (fderiv ℝ (fun w => a n • s.position (P.parameter n w)) z) = _
      rw [hfn, (Llin.toContinuousLinearMap.hasFDerivAt.comp z (P.differentiable n z hz).hasFDerivAt).fderiv]
      rfl
    apply hcongr_left.congr_right
    intro z hz
    have hfn : (fun w => Llin (P.position w)) = Llin.toContinuousLinearMap ∘ P.position := rfl
    rw [hfn, (Llin.toContinuousLinearMap.hasFDerivAt.comp z (P.analytic z hz).differentiableAt.hasFDerivAt).fderiv]
    rfl

/-- Half-turn equivariance of `A.tangentPlane` and `A.leaf` under any involutive spatial half-turn
preserving `L` and `S`. -/
private theorem halfTurn_tangent_and_leaf_equivariance {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (h : s.carrier ≃ₜ s.carrier) (Llin : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (RE : E3 ≃ₗᵢ[ℝ] E3) (hRE_inv : Involutive RE)
    (horth : ∀ u v, Llin u ⬝ᵥ Llin v = u ⬝ᵥ v)
    (hmove : ∀ q, s.position (h q) = Llin (s.position q))
    (hRE_coord : ∀ v, RE (coordinateToEuclidean v) = coordinateToEuclidean (Llin v))
    (hL_inv : ∀ y, RE y ∈ L ↔ y ∈ L) (hS_inv : ∀ y, RE y ∈ S ↔ y ∈ S) :
    (∀ x ∈ L \ S, A.tangentPlane (RE x) = Submodule.map Llin.toLinearMap (A.tangentPlane x)) ∧
    (∀ x y : E3, A.leafRel (RE x) (RE y) ↔ A.leafRel x y) ∧
    (∀ x : E3, RE '' A.leaf x = A.leaf (RE x)) := by
  have hreg_inv (y : E3) : RE y ∈ L \ S ↔ y ∈ L \ S :=
    ⟨fun h => ⟨(hL_inv y).mp h.1, mt (hS_inv y).mpr h.2⟩,
     fun h => ⟨(hL_inv y).mpr h.1, mt (hS_inv y).mp h.2⟩⟩
  have htan : ∀ x ∈ L \ S,
      A.tangentPlane (RE x) = Submodule.map Llin.toLinearMap (A.tangentPlane x) := by
    intro x hx
    have hRx : RE x ∈ L \ S := (hreg_inv x).mpr hx
    let P := A.patches x hx
    let Q := pushPatchHalfTurn s a l L h Llin RE horth hmove hRE_coord hL_inv P
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hQtan := A.tangentPlane_eq_of_patch hRx Q h0 Q.center
    rw [← hQtan]
    have hPtan : A.tangentPlane x = (fderiv ℝ P.position 0).range := by
      unfold BlowdownRegularAtlas.tangentPlane; split_ifs; rfl
    rw [hPtan]
    have hfd : fderiv ℝ Q.position 0 = Llin.toContinuousLinearMap.comp (fderiv ℝ P.position 0) :=
      (Llin.toContinuousLinearMap.hasFDerivAt.comp 0 (P.analytic 0 h0).differentiableAt.hasFDerivAt).fderiv
    rw [hfd]
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨fderiv ℝ P.position 0 u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
  have hstep_map : ∀ u v, A.directStep u v → A.leafRel (RE u) (RE v) := by
    intro u v ⟨hu, hv, r, hr_pos, hr_le, hreg_ball, z, hz_ball, hPz⟩
    have hRu : RE u ∈ L \ S := (hreg_inv u).mpr hu
    let P := A.patches u hu
    let Q := pushPatchHalfTurn s a l L h Llin RE horth hmove hRE_coord hL_inv P
    have hQ_reg : ∀ w ∈ ball (0 : ℂ) r, coordinateToEuclidean (Q.position w) ∈ L \ S := fun w hw => by
      change coordinateToEuclidean (Llin (P.position w)) ∈ L \ S
      rw [← hRE_coord, hreg_inv]
      exact hreg_ball w hw
    have hQz : coordinateToEuclidean (Q.position z) = RE v := by
      change coordinateToEuclidean (Llin (P.position z)) = RE v
      rw [← hRE_coord, hPz]
    have hstay := A.leaf_patch_connected_stays_in_leaf (x := RE u) (y := RE u) (A.mem_leaf_self (RE u))
      Q isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr_pos)
      (ball_subset_ball hr_le) hQ_reg z hz_ball
    rwa [hQz] at hstay
  have hrel_fwd : ∀ u v, A.leafRel u v → A.leafRel (RE u) (RE v) := by
    intro u v huv
    induction huv with
    | rel u v hst => exact hstep_map u v hst
    | refl u => exact Relation.EqvGen.refl (RE u)
    | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hrel_iff : ∀ x y, A.leafRel (RE x) (RE y) ↔ A.leafRel x y := fun x y =>
    ⟨fun hxy => by simpa only [hRE_inv x, hRE_inv y] using hrel_fwd (RE x) (RE y) hxy,
     hrel_fwd x y⟩
  have hleaf_img : ∀ x, RE '' A.leaf x = A.leaf (RE x) := by
    intro x; ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hrel_iff x z).mpr hz
    · intro hy; refine ⟨RE y, ?_, hRE_inv y⟩
      change A.leafRel (RE x) y at hy
      exact (hrel_iff x (RE y)).mp (by simpa only [hRE_inv y] using hy)
  exact ⟨htan, hrel_iff, hleaf_img⟩

/-- **Half-turn equivariance of blowdown tangent planes and leaves** for every normalized two-axis
`PaperSurface`: both `halfTurnX_E3` (`R₁`) and `halfTurnZ_E3` (`R₃`) preserve `L \ S`, transport
`A.tangentPlane` equivariantly, and act as automorphisms of the leaf partition `A.leaf`. -/
theorem two_axis_blowdown_halfTurn_equivariance (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (hLX : ∀ y, halfTurnX_E3 y ∈ L ↔ y ∈ L) (hLZ : ∀ y, halfTurnZ_E3 y ∈ L ↔ y ∈ L)
    (hSX : ∀ y, halfTurnX_E3 y ∈ S ↔ y ∈ S) (hSZ : ∀ y, halfTurnZ_E3 y ∈ S ↔ y ∈ S) :
    (∀ x ∈ L \ S, A.tangentPlane (halfTurnX_E3 x) =
        Submodule.map halfTurnX_linEquiv.toLinearMap (A.tangentPlane x)) ∧
    (∀ x ∈ L \ S, A.tangentPlane (halfTurnZ_E3 x) =
        Submodule.map halfTurnZ_linEquiv.toLinearMap (A.tangentPlane x)) ∧
    (∀ x : E3, halfTurnX_E3 '' A.leaf x = A.leaf (halfTurnX_E3 x)) ∧
    (∀ x : E3, halfTurnZ_E3 '' A.leaf x = A.leaf (halfTurnZ_E3 x)) := by
  obtain ⟨_, _, _, f, g, _, _, _, _, _, _, _, _, _, hfmove, hgmove, _⟩ :=
    paper_coordinate_axes_compactification s horizontal vertical
  obtain ⟨htX, _, hlX⟩ := halfTurn_tangent_and_leaf_equivariance A f halfTurnX_linEquiv
    halfTurnX_E3 halfTurnX_E3_involutive halfTurnX_linEquiv_dot hfmove
    halfTurnX_E3_coord hLX hSX
  obtain ⟨htZ, _, hlZ⟩ := halfTurn_tangent_and_leaf_equivariance A g halfTurnZ_linEquiv
    halfTurnZ_E3 halfTurnZ_E3_involutive halfTurnZ_linEquiv_dot hgmove
    halfTurnZ_E3_coord hLZ hSZ
  exact ⟨htX, htZ, hlX, hlZ⟩

/-- **Automatic discrete normal classification for parallel two-axis blowdowns**:
if `L \ S` is nonempty and every tangent plane `A.tangentPlane x` (`x ∈ L \ S`) is orthogonal to a
fixed unit vector `n₀`, then `n₀` MUST be one of `{±e₁, ±e₂, ±e₃}`. -/
theorem two_axis_blowdown_constant_normal_discrete (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (hLX : ∀ y, halfTurnX_E3 y ∈ L ↔ y ∈ L) (hLZ : ∀ y, halfTurnZ_E3 y ∈ L ↔ y ∈ L)
    (hSX : ∀ y, halfTurnX_E3 y ∈ S ↔ y ∈ S) (hSZ : ∀ y, halfTurnZ_E3 y ∈ S ↔ y ∈ S)
    {x₀ : E3} (hx₀ : x₀ ∈ L \ S) {n₀ : E3} (hn₀ : ‖n₀‖ = 1)
    (hconst : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, ⟪coordinateToEuclidean v, n₀⟫ = 0) :
    n₀ = e1 ∨ n₀ = -e1 ∨ n₀ = e2 ∨ n₀ = -e2 ∨ n₀ = e3 ∨ n₀ = -e3 := by
  obtain ⟨htX, htZ, _, _⟩ := two_axis_blowdown_halfTurn_equivariance s horizontal vertical A
    hLX hLZ hSX hSZ
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  let P := A.patches x₀ hx₀
  let D : ℂ →L[ℝ] E3 := coordinateToEuclidean.comp (fderiv ℝ P.position 0)
  have hD_inj : Injective D := surfaceCartesianEquiv.symm.injective.comp (P.regular 0 h0)
  have hmemP (v : ℂ) : fderiv ℝ P.position 0 v ∈ A.tangentPlane x₀ := by
    rw [← A.tangentPlane_eq_of_patch hx₀ P h0 P.center]; exact ⟨v, rfl⟩
  have horth0 (v : ℂ) : ⟪D v, n₀⟫ = 0 := hconst x₀ hx₀ _ (hmemP v)
  have hX : halfTurnX_E3 n₀ = n₀ ∨ halfTurnX_E3 n₀ = -n₀ := by
    have horthX (v : ℂ) : ⟪D v, halfTurnX_E3 n₀⟫ = 0 := by
      have hRx₀ : halfTurnX_E3 x₀ ∈ L \ S := ⟨(hLX x₀).mpr hx₀.1, mt (hSX x₀).mp hx₀.2⟩
      have hmemR : halfTurnX_linEquiv (fderiv ℝ P.position 0 v) ∈ A.tangentPlane (halfTurnX_E3 x₀) := by
        rw [htX x₀ hx₀]; exact ⟨fderiv ℝ P.position 0 v, hmemP v, rfl⟩
      have h1 : ⟪halfTurnX_E3 (D v), n₀⟫ = 0 := hconst (halfTurnX_E3 x₀) hRx₀ _ hmemR
      have h2 := halfTurnX_E3.inner_map_map (D v) (halfTurnX_E3 n₀)
      rw [halfTurnX_E3_involutive] at h2
      exact h2.symm.trans h1
    rcases regular_plane_unit_normal_choices hD_inj (by rw [halfTurnX_E3.norm_map]; exact hn₀)
        hn₀ horthX horth0 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
  have hZ : halfTurnZ_E3 n₀ = n₀ ∨ halfTurnZ_E3 n₀ = -n₀ := by
    have horthZ (v : ℂ) : ⟪D v, halfTurnZ_E3 n₀⟫ = 0 := by
      have hRz₀ : halfTurnZ_E3 x₀ ∈ L \ S := ⟨(hLZ x₀).mpr hx₀.1, mt (hSZ x₀).mp hx₀.2⟩
      have hmemR : halfTurnZ_linEquiv (fderiv ℝ P.position 0 v) ∈ A.tangentPlane (halfTurnZ_E3 x₀) := by
        rw [htZ x₀ hx₀]; exact ⟨fderiv ℝ P.position 0 v, hmemP v, rfl⟩
      have h1 : ⟪halfTurnZ_E3 (D v), n₀⟫ = 0 := hconst (halfTurnZ_E3 x₀) hRz₀ _ hmemR
      have h2 := halfTurnZ_E3.inner_map_map (D v) (halfTurnZ_E3 n₀)
      rw [halfTurnZ_E3_involutive] at h2
      exact h2.symm.trans h1
    rcases regular_plane_unit_normal_choices hD_inj (by rw [halfTurnZ_E3.norm_map]; exact hn₀)
        hn₀ horthZ horth0 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
  exact parallel_foliation_normal_of_halfTurns n₀ hn₀ hX hZ

/-! ### Part 2: Axis Tangency at Regular Points & Automatic Singular-Axis Containment -/

/-- Any differentiable curve `ψ` into `s.carrier` passing through `q = ψ t₀` has its spatial
derivative `deriv (s.position ∘ ψ) t₀` orthogonal to any global unit normal `N q`. -/
private theorem curve_deriv_orthogonal_to_normal (s : PaperSurface)
    {N : s.carrier → E3}
    (hperp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {ψ : ℝ → s.carrier} {t₀ : ℝ} {dir : Fin 3 → ℝ}
    (hcont : ContinuousAt ψ t₀)
    (hderiv : HasDerivAt (s.position ∘ ψ) dir t₀) :
    ⟪coordinateToEuclidean dir, N (ψ t₀)⟫ = 0 := by
  let q := ψ t₀
  let e := chartAt ℂ q
  have hq : q ∈ e.source := mem_chart_source ℂ q
  have hqt : e q ∈ e.target := e.map_source hq
  obtain ⟨hsmooth, hinj⟩ := s.regular_charts q (e q) hqt
  obtain ⟨σ, hminor, _⟩ := common_coordinate_minor_of_tangent_eq _ _ hinj hinj rfl
  let π : (Fin 3 → ℝ) →L[ℝ] ℂ := spatialGraphProjection (σ 0) (σ 1)
  let F : ℂ → ℂ := π ∘ (s.position ∘ e.symm)
  let Dlin : ℂ →L[ℝ] ℂ := π.comp (fderiv ℝ (s.position ∘ e.symm) (e q))
  have hDinj : Injective Dlin := spatialGraphProjection_injective _ _ _ hminor
  let Deq : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective Dlin.toLinearMap ⟨hDinj, LinearMap.injective_iff_surjective.mp hDinj⟩).toContinuousLinearEquiv
  have hsF : ContDiffAt ℝ 2 F (e q) := π.contDiff.contDiffAt.comp (e q) (hsmooth.of_le (by simp))
  have hdF : HasFDerivAt F (Deq : ℂ →L[ℝ] ℂ) (e q) :=
    π.hasFDerivAt.comp (e q) (hsmooth.differentiableAt (by simp)).hasFDerivAt
  let d := hsF.toOpenPartialHomeomorph F hdF two_ne_zero
  have hd_mem : e q ∈ d.source := hsF.mem_toOpenPartialHomeomorph_source hdF two_ne_zero
  have hd_inv_diff : DifferentiableAt ℝ d.symm (F (e q)) :=
    (hsF.to_localInverse hdF two_ne_zero).differentiableAt two_ne_zero
  have hgerm : (e ∘ ψ) =ᶠ[𝓝 t₀] (d.symm ∘ π ∘ (s.position ∘ ψ)) := by
    have hnear : ∀ᶠ t in 𝓝 t₀, ψ t ∈ e.source ∧ e (ψ t) ∈ d.source :=
      inter_mem (hcont.preimage_mem_nhds (e.open_source.mem_nhds hq))
        (((e.continuousAt hq).comp hcont).preimage_mem_nhds (d.open_source.mem_nhds hd_mem))
    filter_upwards [hnear] with t ⟨ht_src, ht_d⟩
    have h1 : d (e (ψ t)) = π (s.position (ψ t)) := by
      change π (s.position (e.symm (e (ψ t)))) = π (s.position (ψ t))
      rw [e.left_inv ht_src]
    change e (ψ t) = d.symm (π (s.position (ψ t)))
    rw [← h1, d.left_inv ht_d]
  have heψ_diff : DifferentiableAt ℝ (e ∘ ψ) t₀ := by
    have hcomp : DifferentiableAt ℝ (d.symm ∘ π ∘ (s.position ∘ ψ)) t₀ := by
      have hval : π ((s.position ∘ ψ) t₀) = F (e q) := by
        change π (s.position q) = π (s.position (e.symm (e q)))
        rw [e.left_inv hq]
      have h2 : DifferentiableAt ℝ (π ∘ (s.position ∘ ψ)) t₀ :=
        π.differentiableAt.comp t₀ hderiv.differentiableAt
      exact (hval ▸ hd_inv_diff).comp t₀ h2
    exact hcomp.congr_of_eventuallyEq hgerm
  have hpos_germ : (s.position ∘ ψ) =ᶠ[𝓝 t₀] (s.position ∘ e.symm) ∘ (e ∘ ψ) := by
    filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds hq)] with t ht
    change s.position (ψ t) = s.position (e.symm (e (ψ t)))
    rw [e.left_inv ht]
  have hchain : HasDerivAt ((s.position ∘ e.symm) ∘ (e ∘ ψ))
      (fderiv ℝ (s.position ∘ e.symm) (e q) (deriv (e ∘ ψ) t₀)) t₀ :=
    (hsmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀ heψ_diff.hasDerivAt
  have hdir_eq : dir = fderiv ℝ (s.position ∘ e.symm) (e q) (deriv (e ∘ ψ) t₀) :=
    hderiv.unique (hchain.congr_of_eventuallyEq hpos_germ)
  rw [hdir_eq]
  exact hperp q (deriv (e ∘ ψ) t₀)

/-- Similar helper for a 2D map `ψ : ℂ → s.carrier` whose spatial composition is differentiable at `0`. -/
private theorem patch_deriv_orthogonal_to_normal (s : PaperSurface)
    {N : s.carrier → E3}
    (hperp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {ψ : ℂ → s.carrier} {a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun z => a₀ • s.position (ψ z)) 0) (v : ℂ) :
    ⟪coordinateToEuclidean (fderiv ℝ (fun z => a₀ • s.position (ψ z)) 0 v), N (ψ 0)⟫ = 0 := by
  have hpos_diff : DifferentiableAt ℝ (s.position ∘ ψ) 0 := by
    have h1 := hdiff.const_smul a₀⁻¹
    have heq : (a₀⁻¹ • fun z => a₀ • s.position (ψ z)) = s.position ∘ ψ := by
      ext z j
      change a₀⁻¹ * (a₀ * s.position (ψ z) j) = s.position (ψ z) j
      rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
    rwa [heq] at h1
  have hcont : ContinuousAt ψ 0 := by
    have hc : ContinuousAt (s.position ∘ ψ) 0 := hpos_diff.continuousAt
    have him := s.closedEmbedding.isEmbedding.continuousAt_iff (f := ψ) (x := 0)
    exact him.mpr hc
  let γ : ℝ → s.carrier := fun t => ψ (t • v)
  have hγ_cont : ContinuousAt γ 0 := by
    have h1 : ContinuousAt (fun t : ℝ => t • v) 0 := (continuous_id.smul continuous_const).continuousAt
    have hcont' : ContinuousAt ψ ((0 : ℝ) • v) := by rwa [zero_smul]
    exact ContinuousAt.comp (g := ψ) (f := fun t : ℝ => t • v) hcont' h1
  have hγ_deriv : HasDerivAt (s.position ∘ γ) (fderiv ℝ (s.position ∘ ψ) 0 v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt (s.position ∘ ψ) (fderiv ℝ (s.position ∘ ψ) 0) ((0 : ℝ) • v) := by
      rw [zero_smul]; exact hpos_diff.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have horth_pos := curve_deriv_orthogonal_to_normal s hperp hγ_cont hγ_deriv
  have hfd_smul : fderiv ℝ (fun z => a₀ • s.position (ψ z)) 0 v =
      a₀ • fderiv ℝ (s.position ∘ ψ) 0 v := by
    have h1 := (hpos_diff.hasFDerivAt.const_smul a₀).fderiv
    change fderiv ℝ (a₀ • (s.position ∘ ψ)) 0 v = (a₀ • fderiv ℝ (s.position ∘ ψ) 0) v
    rw [h1]
  rw [hfd_smul, map_smul, real_inner_smul_left]
  simp only [γ, zero_smul] at horth_pos
  rw [horth_pos, mul_zero]

/-- **Core axis-tangency theorem at regular blowdown points**:
if a raw `PaperSurface` contains a straight line `r ↦ r • dir` (`dir ≠ 0`), then at every regular
point `x = coordinateToEuclidean (t • dir) ∉ S` of a blowdown regular atlas `(S, L, l, A)` (with
`l ≤ atTop`, `regular`, `outside`), the line direction `dir` lies in `A.tangentPlane x`. -/
private theorem line_direction_mem_tangentPlane_at_regular (s : PaperSurface)
    {dir : Fin 3 → ℝ} (hdir_ne : dir ≠ 0) (hline : ∀ r : ℝ, r • dir ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {t : ℝ} (hreg : coordinateToEuclidean (t • dir) ∈ L \ S) :
    dir ∈ A.tangentPlane (coordinateToEuclidean (t • dir)) := by
  let x : E3 := coordinateToEuclidean (t • dir)
  obtain ⟨γ, hγ_emb, hγ_eq⟩ := embedded_straight_line_parameter s.closedEmbedding.isEmbedding
    0 dir hdir_ne (fun r => by simpa only [zero_add] using hline r)
  have hγ_pos (r : ℝ) : s.position (γ r) = r • dir := by simpa only [zero_add] using hγ_eq r
  let p : ℕ → s.carrier := fun n => γ (t / a n)
  have hp_pos (n : ℕ) : a n • s.position (p n) = t • dir := by
    rw [hγ_pos, smul_smul, mul_div_cancel₀ t (A.positive n).ne']
  have hp_euc (n : ℕ) : a n • coordinateToEuclidean (s.position (p n)) = x := by
    rw [← map_smul, hp_pos]
  obtain ⟨V, hV, B, hbound⟩ := regular x hreg.2
  -- Build a regular limit patch centered literally at p n (via PaperDilationMinimalLimitAlong + restore)
  obtain ⟨R, hRp, hballV⟩ := Metric.mem_nhds_iff.mp hV
  let μ : ℝ := max 1 (max B (4 / R))
  have hμp : 0 < μ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμB : B ≤ μ := (le_max_left B (4 / R)).trans (le_max_right _ _)
  have hμR : 4 ≤ μ * R := (div_le_iff₀ hRp).mp ((le_max_right B (4 / R)).trans (le_max_right 1 _))
  obtain ⟨N₀, htail⟩ := eventually_atTop.mp hbound
  let τ : ℕ → ℕ := fun n => n + N₀
  let b : ℕ → ℝ := fun n => μ * a (τ n)
  let q : ℕ → s.carrier := fun n => p (τ n)
  have hbp (n : ℕ) : 0 < b n := mul_pos hμp (A.positive (τ n))
  have hnorm (n : ℕ) (w : s.carrier)
      (hw : ‖coordinateToEuclidean (centeredCurvatureDilation s.position (q n) (b n) w)‖ ≤ 1) :
      surfaceCurvatureScale (centeredCurvatureDilation s.position (q n) (b n)) w ≤ 2 := by
    have hlen : ‖coordinateToEuclidean (centeredCurvatureDilation s.position (q n) (b n) w)‖ =
        μ * dist (a (τ n) • coordinateToEuclidean (s.position w)) x := by
      rw [← hp_euc (τ n)]
      simp only [centeredCurvatureDilation, map_smul, map_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hbp n), dist_eq_norm, ← smul_sub, abs_of_pos (A.positive (τ n)), b, q]
      ring
    rw [hlen] at hw
    have hclose : dist (a (τ n) • coordinateToEuclidean (s.position w)) x < R := by
      have : dist (a (τ n) • coordinateToEuclidean (s.position w)) x ≤ R / 4 := by
        apply (mul_le_mul_iff_right₀ hμp).mp; nlinarith
      linarith
    have hold := htail (τ n) (Nat.le_add_left N₀ n) w (hballV (mem_ball.mpr hclose))
    have hsc := positive_surface_dilation_curvature s.regular_charts s.minimal (A.positive (τ n)) 0 w
    simp only [sub_zero] at hsc; rw [hsc] at hold
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q n) w (hbp n)]
    apply (div_le_iff₀ (hbp n)).mpr
    have hbd := (div_le_iff₀ (A.positive (τ n))).mp hold
    change surfaceCurvatureScale s.position w ≤ 2 * (μ * a (τ n))
    nlinarith [mul_le_mul_of_nonneg_right hμB (A.positive (τ n)).le, mul_pos hμp (A.positive (τ n))]
  obtain ⟨φ, _, g, X, hjets, hX0, _, hXan, hXharm, hXder, hXlim, hXdlim⟩ :=
    paper_normalized_bounded_dilations_minimal_limit_along s (l.map (fun n => n - N₀)) b hbp q hnorm
  have hXdlim' : TendstoLocallyUniformlyOn
      (fun n => fderiv ℝ (centeredCurvatureDilation s.position (q n) (b n) ∘ φ n)) (fderiv ℝ X)
      (l.map (fun n => n - N₀) : Filter ℕ) (ball 0 (1 / 4096)) :=
    (hXdlim.congr (fun n z hz => ((hjets n).2.2.2 z hz).2.fderiv.symm)).congr_right
      (fun z hz => (hXder z hz).1.fderiv.symm)
  -- Restore original indices keeping ψ n 0 = p n for n ≥ N₀
  let ψ : ℕ → ℂ → s.carrier := fun n => if N₀ ≤ n then φ (n - N₀) else fun _ => p 0
  let Ppos : ℂ → Fin 3 → ℝ := fun z => t • dir + μ⁻¹ • X z
  have hgood : ∀ᶠ n in (l : Filter ℕ), N₀ ≤ n := hfiner (eventually_ge_atTop N₀)
  have hsame (n : ℕ) (hn : N₀ ≤ n) :
      (fun z => a n • s.position (ψ n z)) =
        fun z => t • dir + μ⁻¹ • centeredCurvatureDilation s.position (q (n - N₀)) (b (n - N₀)) (φ (n - N₀) z) := by
    ext z j
    simp only [ψ, ite_eq_left hn, centeredCurvatureDilation, b, q, τ, Nat.sub_add_cancel hn]
    have hpn := congrFun (hp_pos n) j
    change a n * s.position (φ (n - N₀) z) j =
      (t • dir) j + μ⁻¹ * ((μ * a n) * (s.position (φ (n - N₀) z) j - s.position (p n) j))
    rw [← hpn]
    change a n * s.position (φ (n - N₀) z) j =
      a n * s.position (p n) j + μ⁻¹ * ((μ * a n) * (s.position (φ (n - N₀) z) j - s.position (p n) j))
    field_simp [hμp.ne']
    ring
  have hψ0 (n : ℕ) (hn : N₀ ≤ n) : ψ n 0 = p n := by
    simp only [ψ, ite_eq_left hn, (hjets (n - N₀)).1, q, τ, Nat.sub_add_cancel hn]
  have hdiff_ψ (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) :
      DifferentiableAt ℝ (fun w => a n • s.position (ψ n w)) z := by
    by_cases hn : N₀ ≤ n
    · rw [hsame n hn]
      exact (differentiableAt_const _).add
        ((((hjets (n - N₀)).2.2.2 z hz).2.differentiableAt).const_smul μ⁻¹)
    · simp only [ψ, ite_eq_right hn]; exact differentiableAt_const _
  have hPder (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) :
      HasFDerivAt Ppos (μ⁻¹ • fderiv ℝ X z) z :=
    (((hXan z hz).differentiableAt.hasFDerivAt).const_smul μ⁻¹).const_add _
  have hval_lim : TendstoLocallyUniformlyOn (fun n z => a n • s.position (ψ n z)) Ppos
      (l : Filter ℕ) (ball 0 (1 / 4096)) := by
    let L1 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := μ⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
    have h1 := locally_uniform_on_index_pullback (L1.uniformContinuous.comp_tendstoLocallyUniformlyOn hXlim)
      Filter.tendsto_map
    have h2 : TendstoLocallyUniformlyOn (fun (_ : ℕ) (_ : ℂ) => t • dir) (fun _ => t • dir)
        (l : Filter ℕ) (ball (0 : ℂ) (1 / 4096)) :=
      ((tendsto_const_nhds (x := t • dir)).tendstoUniformlyOn_const (ball (0 : ℂ) (1 / 4096))).tendstoLocallyUniformlyOn
    have h3 := h2.add h1
    apply h3.congr_inseparable
    filter_upwards [hgood] with n hn z _
    exact Inseparable.of_eq (congrFun (hsame n hn) z).symm
  have hder_lim : TendstoLocallyUniformlyOn
      (fun n => fderiv ℝ (fun z => a n • s.position (ψ n z))) (fderiv ℝ Ppos)
      (l : Filter ℕ) (ball 0 (1 / 4096)) := by
    let L2 : (ℂ →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] (ℂ →L[ℝ] (Fin 3 → ℝ)) :=
      μ⁻¹ • ContinuousLinearMap.id ℝ (ℂ →L[ℝ] (Fin 3 → ℝ))
    have h1 := locally_uniform_on_index_pullback (L2.uniformContinuous.comp_tendstoLocallyUniformlyOn hXdlim')
      Filter.tendsto_map
    apply (h1.congr_inseparable ?_).congr_right
    · intro z hz; exact (hPder z hz).fderiv.symm
    · filter_upwards [hgood] with n hn z hz
      apply Inseparable.of_eq
      rw [hsame n hn]
      exact ((((hjets (n - N₀)).2.2.2 z hz).2.differentiableAt.hasFDerivAt.const_smul μ⁻¹).const_add _).fderiv.symm
  -- Assemble Q : ActualRegularLimitPatch s a l L x
  let Q : ActualRegularLimitPatch s a l L x :=
    { parameter := ψ
      position := Ppos
      center := by simp [Ppos, hX0, x]
      analytic := fun z hz => by
        convert! analyticAt_const.add ((hXan z hz).const_smul (c := μ⁻¹)) using 1
      harmonic := fun z hz => (harmonicAt_const _).add ((hXharm z hz).const_smul (c := μ⁻¹))
      conformal := fun z hz => by
        rw [conformalCoordinateDerivatives_iff_dot (hPder z hz).differentiableAt, (hPder z hz).fderiv]
        have hnz : finiteGaussTriple (g z) 1 ≠ 0 := by
          intro h0; have h := finiteGaussTriple_horizontal (g z) 1; rw [h0] at h
          norm_num [nullHorizontalMinus] at h
        obtain ⟨_, aa, bb, ab⟩ := nullRealDerivative_conformal (finiteGaussTriple_null (g z) 1) hnz
        have hXconf : ConformalCoordinateDerivatives X z := by
          rw [conformalCoordinateDerivatives_iff_dot (hXder z hz).1.differentiableAt, (hXder z hz).1.fderiv]
          exact ⟨by simpa only [dotProduct, pow_two] using aa.trans bb.symm,
                 by simpa only [dotProduct] using ab⟩
        have hcX := (conformalCoordinateDerivatives_iff_dot (hXan z hz).differentiableAt).mp hXconf
        simp only [_root_.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        exact ⟨by rw [hcX.1], by rw [hcX.2, mul_zero, mul_zero]⟩
      regular := fun z hz => by
        rw [(hPder z hz).fderiv]
        intro u v huv
        exact (hXder z hz).2.1 (smul_right_injective _ (inv_ne_zero hμp.ne') huv)
      in_limit := fun z hz => by
        apply limit_of_actual_points_mem_spatial_limit
          (X := fun n q => a n • coordinateToEuclidean (s.position q)) (p := fun n => ψ n z) _
          (show Tendsto (fun n => a n • coordinateToEuclidean (s.position (ψ n z)))
            (l : Filter ℕ) (𝓝 (coordinateToEuclidean (Ppos z))) from by
              convert (coordinateToEuclidean.continuous.tendsto (Ppos z)).comp (hval_lim.tendsto_at hz) using 1
              funext n; exact (map_smul coordinateToEuclidean _ _).symm)
        intro y hy
        obtain ⟨U, hU, hmiss⟩ := outside y hy
        exact ⟨U, hU, hfiner hmiss⟩
      differentiable := hdiff_ψ
      values := hval_lim
      derivatives := hder_lim }
  -- Now take the global unit normal N on s.carrier and pass N (p n) to a limit n* along l!
  obtain ⟨N, _, hN_unit, hN_perp⟩ := punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  have hN_in_ball : ∀ᶠ n in (l : Filter ℕ), N (p n) ∈ closedBall (0 : E3) 1 :=
    Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hN_unit (p n)).le
  obtain ⟨nstar, _, hnstar_lim⟩ := (isCompact_closedBall (0 : E3) 1).ultrafilter_le_nhds'
    (l.map (fun n => N (p n))) hN_in_ball
  have hnstar_tend : Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 nstar) := hnstar_lim
  have hnstar_unit : ‖nstar‖ = 1 := by
    have h1 := hnstar_tend.norm
    simp only [hN_unit] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Along the line γ, dir is orthogonal to N (p n) for EVERY n
  have hdir_orth_n (n : ℕ) : ⟪coordinateToEuclidean dir, N (p n)⟫ = 0 := by
    have hderiv_γ : HasDerivAt (s.position ∘ γ) dir (t / a n) := by
      have heq : (s.position ∘ γ) = fun r : ℝ => r • dir := funext hγ_pos
      rw [heq]
      simpa only [one_smul] using (hasDerivAt_id' (t / a n)).smul_const dir
    exact curve_deriv_orthogonal_to_normal s hN_perp hγ_emb.continuous.continuousAt hderiv_γ
  have hdir_orth : ⟪coordinateToEuclidean dir, nstar⟫ = 0 := by
    have h1 : Tendsto (fun n => ⟪coordinateToEuclidean dir, N (p n)⟫) (l : Filter ℕ)
        (𝓝 ⟪coordinateToEuclidean dir, nstar⟫) := tendsto_const_nhds.inner hnstar_tend
    have h0' : (fun n => ⟪coordinateToEuclidean dir, N (p n)⟫) = fun _ => (0 : ℝ) :=
      funext hdir_orth_n
    rw [h0'] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Every tangent vector fderiv Q.position 0 v is orthogonal to nstar
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hQ_orth (v : ℂ) : ⟪coordinateToEuclidean (fderiv ℝ Q.position 0 v), nstar⟫ = 0 := by
    have h1 : Tendsto (fun n => coordinateToEuclidean (fderiv ℝ (fun z => a n • s.position (ψ n z)) 0 v))
        (l : Filter ℕ) (𝓝 (coordinateToEuclidean (fderiv ℝ Q.position 0 v))) := by
      have hfd_t := (Q.derivatives.tendsto_at h0)
      have hev_v := ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) v).continuous.tendsto _).comp hfd_t
      exact (coordinateToEuclidean.continuous.tendsto _).comp hev_v
    have h2 : Tendsto (fun n => ⟪coordinateToEuclidean (fderiv ℝ (fun z => a n • s.position (ψ n z)) 0 v), N (p n)⟫)
        (l : Filter ℕ) (𝓝 ⟪coordinateToEuclidean (fderiv ℝ Q.position 0 v), nstar⟫) :=
      h1.inner hnstar_tend
    have hev0 : ∀ᶠ n in (l : Filter ℕ),
        ⟪coordinateToEuclidean (fderiv ℝ (fun z => a n • s.position (ψ n z)) 0 v), N (p n)⟫ = 0 := by
      filter_upwards [hgood] with n hn
      have h := patch_deriv_orthogonal_to_normal s hN_perp (A.positive n).ne' (hdiff_ψ n 0 h0) v
      rwa [hψ0 n hn] at h
    exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
  -- Compare with the canonical unit normal of Q.position at 0: nstar = ± euclideanUnitChartNormal Q.position 0
  let D : ℂ →L[ℝ] E3 := coordinateToEuclidean.comp (fderiv ℝ Q.position 0)
  have hD_inj : Injective D := surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 h0)
  let e0 : OpenPartialHomeomorph ℂ ℂ := (Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have hQ_norm_orth (v : ℂ) : ⟪D v, euclideanUnitChartNormal Q.position 0⟫ = 0 :=
    (chartEuclideanTangent_iff_unitNormal (F := Q.position) (e := e0) (Q.regular 0 h0) (D v)).mp ⟨v, rfl⟩
  have hdir_orth_Q : ⟪coordinateToEuclidean dir, euclideanUnitChartNormal Q.position 0⟫ = 0 := by
    rcases regular_plane_unit_normal_choices hD_inj hnstar_unit
        (euclideanUnitChartNormal_unit (Q.regular 0 h0)) hQ_orth hQ_norm_orth with heq | hneg
    · rw [heq]; exact hdir_orth
    · rw [hneg, inner_neg_right, hdir_orth, neg_zero]
  obtain ⟨u, hu⟩ := (chartEuclideanTangent_iff_unitNormal (F := Q.position) (e := e0) (Q.regular 0 h0)
    (coordinateToEuclidean dir)).mpr hdir_orth_Q
  rw [← A.tangentPlane_eq_of_patch hreg Q h0 Q.center]
  exact ⟨u, surfaceCartesianEquiv.symm.injective hu⟩

/-- At every regular blowdown point `x = (0, 0, t) ∈ x3Axis \ S` of a normalized two-axis
`PaperSurface`, the vertical axis direction `![0, 0, 1]` lies in `A.tangentPlane x`. -/
theorem two_axis_blowdown_vertical_axis_tangent_in_regular (s : PaperSurface)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {t : ℝ} (hreg : coordinateToEuclidean ![0, 0, t] ∈ L \ S) :
    (![0, 0, 1] : Fin 3 → ℝ) ∈ A.tangentPlane (coordinateToEuclidean ![0, 0, t]) := by
  have hne : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by intro h; have := congrFun h 2; norm_num at this
  have hline (r : ℝ) : r • (![0, 0, 1] : Fin 3 → ℝ) ∈ range s.position := by
    have : r • (![0, 0, 1] : Fin 3 → ℝ) = ![0, 0, r] := by ext j; fin_cases j <;> simp
    rw [this]; exact vertical r
  have ht_eq : t • (![0, 0, 1] : Fin 3 → ℝ) = ![0, 0, t] := by ext j; fin_cases j <;> simp
  rw [← ht_eq] at hreg ⊢
  exact line_direction_mem_tangentPlane_at_regular s hne hline A hfiner regular outside hreg

/-- At every regular blowdown point `x = (t, 0, 0) ∈ x1Axis \ S` of a normalized two-axis
`PaperSurface`, the horizontal axis direction `![1, 0, 0]` lies in `A.tangentPlane x`. -/
theorem two_axis_blowdown_horizontal_axis_tangent_in_regular (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {t : ℝ} (hreg : coordinateToEuclidean ![t, 0, 0] ∈ L \ S) :
    (![1, 0, 0] : Fin 3 → ℝ) ∈ A.tangentPlane (coordinateToEuclidean ![t, 0, 0]) := by
  have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by intro h; have := congrFun h 0; norm_num at this
  have hline (r : ℝ) : r • (![1, 0, 0] : Fin 3 → ℝ) ∈ range s.position := by
    have : r • (![1, 0, 0] : Fin 3 → ℝ) = ![r, 0, 0] := by ext j; fin_cases j <;> simp
    rw [this]; exact horizontal r
  have ht_eq : t • (![1, 0, 0] : Fin 3 → ℝ) = ![t, 0, 0] := by ext j; fin_cases j <;> simp
  rw [← ht_eq] at hreg ⊢
  exact line_direction_mem_tangentPlane_at_regular s hne hline A hfiner regular outside hreg

/-- **Automatic `x3Axis ⊆ S` for horizontal-plane blowdowns**: if `L \ S` has horizontal tangent
planes (`∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 2 = 0`), then EVERY point of `x3Axis` MUST be
singular (`x3Axis ⊆ S`). -/
theorem two_axis_horizontal_foliation_forces_x3Axis_subset_S (s : PaperSurface)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hx3L : x3Axis ⊆ L)
    (hhoriz : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 2 = 0) :
    x3Axis ⊆ S := by
  rintro _ ⟨t, rfl⟩
  by_contra hnotS
  have hreg : coordinateToEuclidean ![0, 0, t] ∈ L \ S := ⟨hx3L ⟨t, rfl⟩, hnotS⟩
  have hmem := two_axis_blowdown_vertical_axis_tangent_in_regular s vertical A hfiner regular outside hreg
  have h0 := hhoriz _ hreg _ hmem
  norm_num at h0

/-- Symmetric automatic `x1Axis ⊆ S` when `L \ S` has tangent planes perpendicular to `e₁`. -/
theorem two_axis_x1_foliation_forces_x1Axis_subset_S (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hx1L : x1Axis ⊆ L)
    (hperp1 : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 0 = 0) :
    x1Axis ⊆ S := by
  rintro _ ⟨t, rfl⟩
  by_contra hnotS
  have hreg : coordinateToEuclidean ![t, 0, 0] ∈ L \ S := ⟨hx1L ⟨t, rfl⟩, hnotS⟩
  have hmem := two_axis_blowdown_horizontal_axis_tangent_in_regular s horizontal A hfiner regular outside hreg
  have h0 := hperp1 _ hreg _ hmem
  norm_num at h0

/-! ### Part 3: Complete Punctured-Plane Foliation Rigidity -/

private theorem punctured_horizontal_plane_isPreconnected (c : ℝ) :
    IsPreconnected ({y : E3 | ⟪y, e3⟫ = c} \ x3Axis) := by
  have hC : IsPreconnected (({0}ᶜ : Set ℂ)) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected
  let φ : ℂ → E3 := fun z => coordinateToEuclidean ![z.re, z.im, c]
  have hφ_cont : Continuous φ :=
    coordinateToEuclidean.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact Complex.continuous_re
      · exact Complex.continuous_im
      · exact continuous_const)
  have himg : φ '' ({0}ᶜ : Set ℂ) = {y : E3 | ⟪y, e3⟫ = c} \ x3Axis := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · change ⟪coordinateToEuclidean ![z.re, z.im, c], coordinateToEuclidean ![0, 0, 1]⟫ = c
        rw [inner_coord]; simp [dotProduct, Fin.sum_univ_three]
      · rintro ⟨s, hs⟩
        apply hz
        have h0 := congrArg (fun v : E3 => v 0) hs
        have h1 := congrArg (fun v : E3 => v 1) hs
        simp [φ] at h0 h1
        exact Complex.ext h0.symm h1.symm
    · rintro ⟨hy_plane, hy_not⟩
      change ⟪y, e3⟫ = c at hy_plane
      have hy2 : y 2 = c := by
        have h1 : ⟪y, e3⟫ = y 2 := by
          rw [inner_eq_dot]; simp [e3, dotProduct, Fin.sum_univ_three]
        linarith
      let z : ℂ := ⟨y 0, y 1⟩
      have hz : z ≠ 0 := by
        intro hz0
        apply hy_not
        refine ⟨c, ?_⟩
        apply PiLp.ext; intro j; fin_cases j
        · simpa [z] using (congrArg Complex.re hz0).symm
        · simpa [z] using (congrArg Complex.im hz0).symm
        · simpa using hy2.symm
      refine ⟨z, hz, ?_⟩
      apply PiLp.ext; intro j; fin_cases j <;> simp [φ, z, hy2]
  rw [← himg]
  exact hC.image φ hφ_cont.continuousOn

private theorem punctured_x1_plane_isPreconnected (c : ℝ) :
    IsPreconnected ({y : E3 | ⟪y, e1⟫ = c} \ x1Axis) := by
  have hC : IsPreconnected (({0}ᶜ : Set ℂ)) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected
  let φ : ℂ → E3 := fun z => coordinateToEuclidean ![c, z.re, z.im]
  have hφ_cont : Continuous φ :=
    coordinateToEuclidean.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact continuous_const
      · exact Complex.continuous_re
      · exact Complex.continuous_im)
  have himg : φ '' ({0}ᶜ : Set ℂ) = {y : E3 | ⟪y, e1⟫ = c} \ x1Axis := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · change ⟪coordinateToEuclidean ![c, z.re, z.im], coordinateToEuclidean ![1, 0, 0]⟫ = c
        rw [inner_coord]; simp [dotProduct, Fin.sum_univ_three]
      · rintro ⟨s, hs⟩
        apply hz
        have h1 := congrArg (fun v : E3 => v 1) hs
        have h2 := congrArg (fun v : E3 => v 2) hs
        simp [φ] at h1 h2
        exact Complex.ext h1.symm h2.symm
    · rintro ⟨hy_plane, hy_not⟩
      change ⟪y, e1⟫ = c at hy_plane
      have hy0 : y 0 = c := by
        have h1 : ⟪y, e1⟫ = y 0 := by
          rw [inner_eq_dot]; simp [e1, dotProduct, Fin.sum_univ_three]
        linarith
      let z : ℂ := ⟨y 1, y 2⟩
      have hz : z ≠ 0 := by
        intro hz0
        apply hy_not
        refine ⟨c, ?_⟩
        apply PiLp.ext; intro j; fin_cases j
        · simpa using hy0.symm
        · simpa [z] using (congrArg Complex.re hz0).symm
        · simpa [z] using (congrArg Complex.im hz0).symm
      refine ⟨z, hz, ?_⟩
      apply PiLp.ext; intro j; fin_cases j <;> simp [φ, z, hy0]
  rw [← himg]
  exact hC.image φ hφ_cont.continuousOn

/-- **Complete horizontal-foliation rigidity for two-axis blowdowns**:
if a blowdown regular atlas `(S, L, l, A)` of a normalized two-axis `PaperSurface` has horizontal
tangent planes on `L \ S`, `S` meets each horizontal plane in at most one point, and each leaf is
relatively closed in `{y | y 2 = c} \ S`, then **automatically**:
1. `S = x3Axis` (WITHOUT assuming `S` meets every horizontal plane!), AND
2. Every leaf `A.leaf x` (`x ∈ L \ x3Axis`) equals the ENTIRE punctured horizontal plane
   `{y : E3 | y 2 = x 2} \ x3Axis`. -/
theorem two_axis_horizontal_foliation_complete_rigidity (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V ∧
        B < surfaceCurvatureScale (fun w => a n • s.position w) q)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hhoriz : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 2 = 0)
    (huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 2 = t → y 2 = t → x = y)
    (hclosed_leaf : ∀ x ∈ L \ S, ∃ F : Set E3, IsClosed F ∧
      A.leaf x = F ∩ ({y : E3 | ⟪y, e3⟫ = ⟪x, e3⟫} \ S)) :
    S = x3Axis ∧ ∀ x ∈ L \ x3Axis, A.leaf x = {y : E3 | y 2 = x 2} \ x3Axis := by
  obtain ⟨_, hx3L, _, _, _, _, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  have hS_sub : S ⊆ x3Axis := two_axis_singular_subset_x3Axis hSZ huniq
  have hx3_sub : x3Axis ⊆ S :=
    two_axis_horizontal_foliation_forces_x3Axis_subset_S s vertical A hfiner regular outside hx3L hhoriz
  have hS_eq : S = x3Axis := Subset.antisymm hS_sub hx3_sub
  refine ⟨hS_eq, ?_⟩
  intro x hx
  have hxS : x ∈ L \ S := hS_eq ▸ hx
  have he3_unit : ‖e3‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [e3, norm_coord_sq]; norm_num
  have horth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, e3⟫ = 0 := by
    intro y hy v hv
    have hyS : y ∈ L \ S := A.leaf_subset_regular hxS hy
    rw [e3, inner_coord]; simp [dotProduct, Fin.sum_univ_three, hhoriz y hyS v hv]
  have hconn : IsPreconnected ({y : E3 | ⟪y, e3⟫ = ⟪x, e3⟫} \ S) := by
    rw [hS_eq]; exact punctured_horizontal_plane_isPreconnected ⟪x, e3⟫
  have hleaf := A.leaf_eq_plane_sdiff_singular_of_closed hxS he3_unit horth hconn (hclosed_leaf x hxS)
  rw [hleaf, hS_eq]
  ext y
  have hiy : ⟪y, e3⟫ = y 2 := by rw [inner_eq_dot]; simp [e3, dotProduct, Fin.sum_univ_three]
  have hix : ⟪x, e3⟫ = x 2 := by rw [inner_eq_dot]; simp [e3, dotProduct, Fin.sum_univ_three]
  constructor
  · rintro ⟨hy1, hy2⟩; exact ⟨by change y 2 = x 2; rw [← hiy, ← hix]; exact hy1, hy2⟩
  · rintro ⟨hy1, hy2⟩; exact ⟨by change ⟪y, e3⟫ = ⟪x, e3⟫; rw [hiy, hix]; exact hy1, hy2⟩

/-- **Symmetric complete `x₁`-foliation rigidity for two-axis blowdowns**:
automatically forces `S = x1Axis` and every leaf `A.leaf x` (`x ∈ L \ x1Axis`) to equal the ENTIRE
punctured plane `{y : E3 | y 0 = x 0} \ x1Axis`. -/
theorem two_axis_x1_foliation_complete_rigidity (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V ∧
        B < surfaceCurvatureScale (fun w => a n • s.position w) q)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hperp1 : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 0 = 0)
    (huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 0 = t → y 0 = t → x = y)
    (hclosed_leaf : ∀ x ∈ L \ S, ∃ F : Set E3, IsClosed F ∧
      A.leaf x = F ∩ ({y : E3 | ⟪y, e1⟫ = ⟪x, e1⟫} \ S)) :
    S = x1Axis ∧ ∀ x ∈ L \ x1Axis, A.leaf x = {y : E3 | y 0 = x 0} \ x1Axis := by
  obtain ⟨hx1L, _, _, _, _, hSX, _, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  have hS_sub : S ⊆ x1Axis := two_axis_singular_subset_x1Axis hSX huniq
  have hx1_sub : x1Axis ⊆ S :=
    two_axis_x1_foliation_forces_x1Axis_subset_S s horizontal A hfiner regular outside hx1L hperp1
  have hS_eq : S = x1Axis := Subset.antisymm hS_sub hx1_sub
  refine ⟨hS_eq, ?_⟩
  intro x hx
  have hxS : x ∈ L \ S := hS_eq ▸ hx
  have he1_unit : ‖e1‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [e1, norm_coord_sq]; norm_num
  have horth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, e1⟫ = 0 := by
    intro y hy v hv
    have hyS : y ∈ L \ S := A.leaf_subset_regular hxS hy
    rw [e1, inner_coord]; simp [dotProduct, Fin.sum_univ_three, hperp1 y hyS v hv]
  have hconn : IsPreconnected ({y : E3 | ⟪y, e1⟫ = ⟪x, e1⟫} \ S) := by
    rw [hS_eq]; exact punctured_x1_plane_isPreconnected ⟪x, e1⟫
  have hleaf := A.leaf_eq_plane_sdiff_singular_of_closed hxS he1_unit horth hconn (hclosed_leaf x hxS)
  rw [hleaf, hS_eq]
  ext y
  have hiy : ⟪y, e1⟫ = y 0 := by rw [inner_eq_dot]; simp [e1, dotProduct, Fin.sum_univ_three]
  have hix : ⟪x, e1⟫ = x 0 := by rw [inner_eq_dot]; simp [e1, dotProduct, Fin.sum_univ_three]
  constructor
  · rintro ⟨hy1, hy2⟩; exact ⟨by change y 0 = x 0; rw [← hiy, ← hix]; exact hy1, hy2⟩
  · rintro ⟨hy1, hy2⟩; exact ⟨by change ⟪y, e1⟫ = ⟪x, e1⟫; rw [hiy, hix]; exact hy1, hy2⟩

end TwoAxisHelicoid.Paper
