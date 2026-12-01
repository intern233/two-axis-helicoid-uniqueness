import TwoAxisHelicoid.SpacerCorII37
import TwoAxisHelicoid.CM1F6StripData
import TwoAxisHelicoid.AlmostFlatSubsectorSublinear
import TwoAxisHelicoid.TubeTrappedTrap
import TwoAxisHelicoid.TubeSheetUpgrade

/-!
# Node H6 Surface Assembly: CM I Corollary II.3.7-R1 on an Immersed F6 Spacer Disk

Wires `SpacerCorII37`, `CM1F6StripData`, `AlmostFlatSubsectorSublinear`, and `TubeTrappedTrap` into
a ready-to-call surface-level Corollary II.3.7-R1 parametrized cleanly over the Node H5 interface
`CM1CorII31Step` (discharged by `CM1SpacerCorII31.lean`):

1. `CM1SpacerDiskContext`: shared F6 disk + spacer `(M, Y)` + near/far boundary context.
2. `CM1SpacerVerticalPresence`: E-trap vertical spacer presence between consecutive sheets over an
   inner anchor annulus.
3. `CM1CorII31Step`: crisp Node H5 interface (Corollary II.3.1-R1 extension of the middle `m`
   sheets from `R₂` to `ω * R₂` with slope `≤ spacerKappaPrime`, consecutive-sheet gap
   `≤ (1/6400) * r`, and curvature `√2 κ r ≤ ε` on `((9/10) * R₂, ω * R₂)`).
4. `cm1_spacer_sector_trapped_walls`: builds `TrappedWalls`, `TrappedScale` (`r(z) = ‖z‖ / 64`),
   and `C^∞` minimal graph data for consecutive sheets of any horizontal `AlmostFlatMultigraph` on
   the polar sector `cm1PolarSector r_lo r_hi θ₀ (π / 3)`.
5. `cm1_spacer_corII37_order_and_harnack`: proves strict sheet ordering `u_M w < u_M (w + 2πi)`,
   `InjOn Ψ_M`, `TrappedPresence`, and radial Harnack gap `≤ δ_p * R₂ / 1.0001` across the inner
   `(m - 2)` turns.
6. `cm1_spacer_corII37_sublinear_growth`: proves unconditional CM I `(II.2.14)` at `α = 1/2`,
   `w_M(s, θ) ≤ √(s / R₂) * w_M(R₂, θ)` on the fixed middle sheet `θ ∈ [θ_mid, θ_mid + 2π]`,
   `s ∈ [R₂, 2 * R₂]`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Shared F6 spacer-disk context and Node H5 interface (`CM1CorII31Step`) -/

/-- Shared geometric context for the CM I spacer route on an unconditionally immersed F6 Morrey
disk `Q` avoiding an embedded regular minimal surface `(M, Y)` with near/far boundary split. -/
structure CM1SpacerDiskContext (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] where
  δ : 𝔼 → ℝ
  hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ
  U : TopologicalSpace.Opens 𝔼
  hU : ∀ x, x ∈ U ↔ 0 < δ x
  flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 →
    ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w)
  γU : freeLoop U
  hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU
  q : C(closedDisk, U)
  hq : IsMorreyDisk (canonicalPositiveDomainMetric
    (euclideanMetric (E := 𝔼)) hδ U hU) γU q
  Q : ℂ → U
  hQ : SmoothDiskExtension (E := 𝔼) q Q
  hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1
  core : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1
  harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z
  Y : M → Fin 3 → ℝ
  continuousY : Continuous Y
  regularY : ∀ y : M, RegularImmersionChart Y (chartAt ℂ y)
  minimalY : ∀ y : M, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0
  O : Set (Fin 3 → ℝ)
  properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K)
  avoid : ∀ y : M, ∀ a ∈ ball (0 : ℂ) 1, surfaceCartesianEquiv (Q a : 𝔼) ≠ Y y
  Near : Set ℂ
  nearSub : Near ⊆ sphere (0 : ℂ) 1
  connNear : IsPreconnected Near
  a_slab : ℝ
  Rf : ℝ
  hRf_pos : 0 < Rf
  nearSlab : ∀ z ∈ Near, |surfaceCartesianEquiv (Q z : 𝔼) 0| ≤ a_slab
  farBig : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → Rf ≤ ‖(Q z : 𝔼)‖
  roomO : ∀ P : Fin 3 → ℝ, ‖coordinateToEuclidean P‖ < Rf → P ∈ O

/-- Cartesian parametrization `F : ℂ → Fin 3 → ℝ` of the F6 disk in a `CM1SpacerDiskContext`. -/
def CM1SpacerDiskContext.F {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) : ℂ → Fin 3 → ℝ :=
  fun z => surfaceCartesianEquiv (ctx.Q z : 𝔼)

/-- E-trap vertical spacer presence between consecutive sheets of a horizontal multigraph over
`(r_a, r_b)`. -/
def CM1SpacerVerticalPresence {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (u : ℂ → ℝ) (r_a r_b α : ℝ) (N : ℕ) : Prop :=
  ∀ w ∈ almostFlatLogRegion r_a r_b α N,
    w + logarithmicGraphStep ∈ almostFlatLogRegion r_a r_b α N →
    ∃ q : M, spatialGraphProjection 0 1 (ctx.Y q) = Complex.exp w ∧
      u w < ctx.Y q 2 ∧ ctx.Y q 2 < u (w + logarithmicGraphStep)

/-- Connected escape path inside `closedBall (0 : ℂ) 1` from `y` to `ctx.Near` staying inside
`{‖Π(F z)‖ ≤ r}` (matches both `param_disk_cross_setting_exists` and `param_disk_recov_escape`). -/
def CM1SpacerEscape {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (r : ℝ) (y : ℂ) : Prop :=
  ∃ K : Set ℂ, IsPreconnected K ∧ y ∈ K ∧ (K ∩ sphere (0 : ℂ) 1).Nonempty ∧
    K ⊆ closedBall (0 : ℂ) 1 ∧ K ∩ sphere (0 : ℂ) 1 ⊆ ctx.Near ∧
    ∀ z ∈ K, ‖spatialGraphProjection 0 1 (ctx.F z)‖ ≤ r

theorem CM1SpacerEscape.toRecov {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {ctx : CM1SpacerDiskContext M} {r : ℝ} {y : ℂ} (h : CM1SpacerEscape ctx r y) :
    param_disk_recov_escape ctx.F ctx.Near r y := by
  obtain ⟨K, connK, yK, meet, -, nearSub, low⟩ := h
  exact ⟨K, connK, yK, meet, nearSub, low⟩

/-- **Node H5 Interface (`CM1CorII31Step`)**: Corollary II.3.1-R1 on an immersed F6 spacer disk
`ctx` (discharged unconditionally by `CM1SpacerCorII31.lean`). -/
def CM1CorII31Step : Prop :=
  ∀ {w_ext ε : ℝ} {m : ℕ}, 8 < w_ext → 1 ≤ m → 0 < ε → ε ≤ 1 / 10 ^ 6 →
    ∃ (Ω₁ δ : ℝ) (m₀ k_M : ℕ),
      12 < Ω₁ ∧ 0 < δ ∧ δ ≤ spacerCorII31Delta w_ext ∧
      k_M + m ≤ m₀ ∧ 1 ≤ k_M ∧ m + 2 ≤ m₀ ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        (ctx : CM1SpacerDiskContext M)
        {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
        {r₂ r_E R₂ α τ₁ : ℝ},
        0 < r₂ → 2 * r₂ ≤ r_E → r_E ≤ R₂ →
        4 * Ω₁ * r_E < R₂ → 4 * Ω₁ * w_ext * R₂ < ctx.Rf →
        ctx.a_slab < r_E / 2 →
        0 ≤ τ₁ → τ₁ ≤ 1 / 10 ^ 6 →
        AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
          (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
          (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁ →
        (∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
          w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
          u_g w < u_g (w + logarithmicGraphStep)) →
        (∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
          |u_g w| ≤ r₂ / 2 + τ₁ * Real.exp w.re) →
        (∀ (t θ : ℝ), r₂ < t → t < R₂ → α < θ → θ < α + 2 * Real.pi →
          u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
            u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ (1 / 6400 : ℝ) * t) →
        (∀ θ : ℝ, α < θ → θ < α + 2 * Real.pi →
          ∀ t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂,
            u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
              u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ δ * R₂) →
        CM1SpacerVerticalPresence ctx u_g r₂ r_E α m₀ →
        (∃ w_η ∈ almostFlatLogRegion r₂ r_E α m₀,
          CM1SpacerEscape ctx r_E (Ψ_g w_η : ℂ)) →
        let α_M := α + 2 * Real.pi * (k_M : ℝ)
        ∃ (Ψ_M : ℂ → barrierRegularLocus ctx.Q) (u_M : ℂ → ℝ),
          AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
            (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ (w_ext * R₂) α_M m spacerKappaPrime ∧
          (∀ w ∈ almostFlatLogRegion r₂ R₂ α_M m, Ψ_M w = Ψ_g w ∧ u_M w = u_g w) ∧
          (∀ w ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m,
            w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m →
            |u_M (w + logarithmicGraphStep) - u_M w| ≤ (1 / 6400 : ℝ) * Real.exp w.re) ∧
          (∀ w ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m,
            |u_M w| ≤ r₂ / 2 + spacerKappaPrime * Real.exp w.re) ∧
          (∀ w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) α_M m,
            Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_M w) *
              Real.exp w.re ≤ ε)

/-! ## 2. Open polar sectors, smooth log branch, and sector `TrappedWalls`/`TrappedScale` -/

private theorem cm1_norm_rot (θ₀ : ℝ) (z : ℂ) :
    ‖z * Complex.exp (-((θ₀ : ℂ) * I))‖ = ‖z‖ := by
  rw [norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Open polar sector `{z ∈ ℂ | r_lo < ‖z‖ < r_hi, Re(z e^{-iθ₀}) > 0, |arg(z e^{-iθ₀})| < β}`. -/
def cm1PolarSector (r_lo r_hi θ₀ β : ℝ) : Set ℂ :=
  {z : ℂ | r_lo < ‖z‖ ∧ ‖z‖ < r_hi ∧
    0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re ∧
    |Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I)))| < β}

/-- Smooth complex logarithm branch centered at ray `θ₀`: `log(z e^{-iθ₀}) + i θ₀`. -/
def cm1SectorLog (θ₀ : ℝ) (z : ℂ) : ℂ :=
  Complex.log (z * Complex.exp (-((θ₀ : ℂ) * I))) + (θ₀ : ℂ) * I

private theorem cm1SectorLog_re (θ₀ : ℝ) (z : ℂ) :
    (cm1SectorLog θ₀ z).re = Real.log ‖z‖ := by
  unfold cm1SectorLog
  rw [add_re, Complex.log_re, cm1_norm_rot]
  simp

private theorem cm1SectorLog_im (θ₀ : ℝ) (z : ℂ) :
    (cm1SectorLog θ₀ z).im = θ₀ + Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I))) := by
  unfold cm1SectorLog
  rw [add_im, Complex.log_im]
  simp [add_comm]

private theorem cm1SectorLog_exp {θ₀ : ℝ} {z : ℂ}
    (hre : 0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re) :
    Complex.exp (cm1SectorLog θ₀ z) = z := by
  have hne : z * Complex.exp (-((θ₀ : ℂ) * I)) ≠ 0 := fun h0 => by
    rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  unfold cm1SectorLog
  rw [Complex.exp_add, Complex.exp_log hne, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private theorem cm1SectorLog_hasFDerivAt {θ₀ : ℝ} {z : ℂ}
    (hre : 0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re) :
    HasFDerivAt (cm1SectorLog θ₀)
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z := by
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hlog : HasFDerivAt Complex.log
      ((ContinuousLinearMap.toSpanSingleton ℂ (z * e)⁻¹).restrictScalars ℝ) (z * e) :=
    (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
  let L_e : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ
  have hmul : HasFDerivAt (fun w : ℂ => w * e) L_e z := L_e.hasFDerivAt
  have hcomp := (hlog.comp z hmul).add_const ((θ₀ : ℂ) * I)
  have hL : (ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ =
      ((ContinuousLinearMap.toSpanSingleton ℂ (z * e)⁻¹).restrictScalars ℝ).comp L_e := by
    ext d
    change d * z⁻¹ = (d * e) * (z * e)⁻¹
    field_simp [he_ne]
  rw [hL]
  exact hcomp

private theorem cm1SectorLog_contDiffAt {θ₀ : ℝ} {z : ℂ}
    (hre : 0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re) :
    ContDiffAt ℝ ∞ (cm1SectorLog θ₀) z := by
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hlog : ContDiffAt ℝ ∞ Complex.log (z * e) :=
    ((analyticAt_id (𝕜 := ℂ) (z := z * e)).clog hslit).contDiffAt.restrict_scalars ℝ
  have hmul : ContDiffAt ℝ ∞ (fun w : ℂ => w * e) z := contDiffAt_id.mul contDiffAt_const
  exact (hlog.comp z hmul).add contDiffAt_const

private theorem cm1PolarSector_isOpen (r_lo r_hi θ₀ β : ℝ) :
    IsOpen (cm1PolarSector r_lo r_hi θ₀ β) := by
  rw [Metric.isOpen_iff]
  intro z hz
  have hre_open : IsOpen {w : ℂ | 0 < (w * Complex.exp (-((θ₀ : ℂ) * I))).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  have hnorm_open : IsOpen {w : ℂ | r_lo < ‖w‖ ∧ ‖w‖ < r_hi} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hslit : z * Complex.exp (-((θ₀ : ℂ) * I)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hz.2.2.1)
  have hrot_cont : ContinuousAt (fun w : ℂ => w * Complex.exp (-((θ₀ : ℂ) * I))) z :=
    (continuous_id.mul continuous_const).continuousAt
  have harg_cont : ContinuousAt (fun w : ℂ => |Complex.arg (w * Complex.exp (-((θ₀ : ℂ) * I)))|) z :=
    continuous_abs.continuousAt.comp
      ((Complex.continuousAt_arg hslit).comp (f := fun w : ℂ => w * Complex.exp (-((θ₀ : ℂ) * I))) hrot_cont)
  have hnhds : cm1PolarSector r_lo r_hi θ₀ β ∈ 𝓝 z := by
    have h1 := hnorm_open.mem_nhds ⟨hz.1, hz.2.1⟩
    have h2 := hre_open.mem_nhds hz.2.2.1
    have h3 : {w : ℂ | |Complex.arg (w * Complex.exp (-((θ₀ : ℂ) * I)))| < β} ∈ 𝓝 z :=
      harg_cont.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds hz.2.2.2)
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    exact ⟨hw1.1, hw1.2, hw2, hw3⟩
  exact Metric.mem_nhds_iff.mp hnhds

private theorem cm1PolarSector_isPreconnected {r_lo r_hi θ₀ β : ℝ}
    (hr_lo : 0 < r_lo) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi / 2) :
    IsPreconnected (cm1PolarSector r_lo r_hi θ₀ β) := by
  let R : Set (ℝ × ℝ) := Ioo (Real.log r_lo) (Real.log r_hi) ×ˢ Ioo (-β) β
  let f : ℝ × ℝ → ℂ := fun p => Complex.exp ((p.1 : ℂ) + ((θ₀ + p.2 : ℝ) : ℂ) * I)
  have hconv : Convex ℝ R := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hcont : Continuous f := by
    refine Complex.continuous_exp.comp ?_
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_snd)).mul continuous_const)
  by_cases hlt : r_lo < r_hi
  · have hr_hi : 0 < r_hi := hr_lo.trans hlt
    have himg' : f '' R = cm1PolarSector r_lo r_hi θ₀ β := by
      ext z
      constructor
      · rintro ⟨⟨t, φ⟩, ⟨⟨ht1, ht2⟩, ⟨hφ1, hφ2⟩⟩, rfl⟩
        have hnorm : ‖f (t, φ)‖ = Real.exp t := by dsimp only [f]; rw [Complex.norm_exp]; simp
        have hrot : f (t, φ) * Complex.exp (-((θ₀ : ℂ) * I)) =
            ((Real.exp t : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
          dsimp only [f]; rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hre : (f (t, φ) * Complex.exp (-((θ₀ : ℂ) * I))).re = Real.exp t * Real.cos φ := by
          rw [hrot, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
        have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have harg : Complex.arg (f (t, φ) * Complex.exp (-((θ₀ : ℂ) * I))) = φ := by
          rw [hrot, Complex.arg_real_mul _ (Real.exp_pos t), Complex.exp_mul_I,
            Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        exact ⟨by rw [hnorm]; exact (Real.exp_log hr_lo).symm ▸ Real.exp_lt_exp.mpr ht1,
          by rw [hnorm]; exact (Real.exp_log hr_hi).symm ▸ Real.exp_lt_exp.mpr ht2,
          by rw [hre]; exact mul_pos (Real.exp_pos t) hcos,
          by rw [harg, abs_lt]; exact ⟨hφ1, hφ2⟩⟩
      · intro hz
        have hz_pos : 0 < ‖z‖ := hr_lo.trans hz.1
        refine ⟨(Real.log ‖z‖, Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I)))),
          ⟨⟨Real.log_lt_log hr_lo hz.1, Real.log_lt_log hz_pos hz.2.1⟩, abs_lt.mp hz.2.2.2⟩, ?_⟩
        have hEq : ((Real.log ‖z‖ : ℝ) : ℂ) +
            ((θ₀ + Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I))) : ℝ) : ℂ) * I =
            cm1SectorLog θ₀ z := by
          apply Complex.ext <;> simp [cm1SectorLog_re, cm1SectorLog_im]
        dsimp only [f]; rw [hEq, cm1SectorLog_exp hz.2.2.1]
    rw [← himg']
    exact hconv.isPreconnected.image f hcont.continuousOn
  · have hempty : cm1PolarSector r_lo r_hi θ₀ β = ∅ := by
      ext z; simp only [mem_empty_iff_false, iff_false]; intro hz; linarith [hz.1, hz.2.1]
    rw [hempty]; exact isPreconnected_empty

/-- Angle perturbation lemma: if `‖w - z‖ ≤ c * ‖z‖` with `0 ≤ c ≤ 1 / 8`, `0 < z.re`,
`|arg z| < β`, and `β + 2 * c ≤ π / 2`, then `0 < w.re` and `|arg w| < β + 2 * c`. -/
private theorem cm1_polar_ball_angle_shift {z w : ℂ} {c β : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 8) (hz_re : 0 < z.re)
    (hz_arg : |Complex.arg z| < β) (hβ_hi : β + 2 * c ≤ Real.pi / 2)
    (hdist : ‖w - z‖ ≤ c * ‖z‖) :
    0 < w.re ∧ |Complex.arg w| < β + 2 * c := by
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, zero_re] at hz_re; exact lt_irrefl 0 hz_re
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  set q : ℂ := w / z
  have hq_sub : ‖q - 1‖ ≤ c := by
    have heq : q - 1 = (w - z) / z := by dsimp only [q]; field_simp [hz_ne]
    rw [heq, norm_div, div_le_iff₀ hz_pos]; exact hdist
  have hq_re : 1 - c ≤ q.re := by
    have h1 := (abs_le.mp ((abs_re_le_norm (q - 1)).trans hq_sub)).1
    simp only [sub_re, one_re] at h1; linarith
  have hq_re_pos : 0 < q.re := by linarith
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, zero_re] at hq_re_pos; exact lt_irrefl 0 hq_re_pos
  have hq_norm : 1 - c ≤ ‖q‖ := hq_re.trans (Complex.re_le_norm q)
  have hq_im : |q.im| ≤ c := by
    have h1 := (abs_im_le_norm (q - 1)).trans hq_sub
    simpa only [sub_im, one_im, sub_zero] using h1
  have hq_arg_lt : |Complex.arg q| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re_pos)
  have hsin_q : Real.sin |Complex.arg q| ≤ c / (1 - c) := by
    have hsin_eq : Real.sin |Complex.arg q| = |q.im| / ‖q‖ := by
      have h1 : |Real.sin (Complex.arg q)| = |q.im| / ‖q‖ := by
        rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hq_ne)]
      rw [← h1]
      rcases le_total 0 (Complex.arg q) with hge | hle
      · rw [abs_of_nonneg hge,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge
            (by linarith [(abs_lt.mp hq_arg_lt).2, Real.pi_pos]))]
      · rw [abs_of_nonpos hle, Real.sin_neg,
          abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle
            (by linarith [(abs_lt.mp hq_arg_lt).1, Real.pi_pos]))]
    rw [hsin_eq]
    exact div_le_div₀ hc0 hq_im (by linarith) hq_norm
  have hq_arg_le : |Complex.arg q| ≤ 2 * c := by
    by_cases hc_zero : c = 0
    · subst hc_zero
      have hq1 : q = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp hq_sub)
      rw [hq1, Complex.arg_one, abs_zero]; norm_num
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
    have hsin_2c : c / (1 - c) < Real.sin (2 * c) := by
      have h1 := Real.sin_gt_sub_cube (by linarith : 0 < 2 * c)
      have hsq : c ^ 2 ≤ c / 8 := by nlinarith only [hc_pos, hc]
      have hcube : (2 * c) ^ 3 ≤ c / 8 := by
        have : (2 * c) ^ 3 = 8 * c * c ^ 2 := by ring
        nlinarith only [this, hsq, hc_pos, hc]
      have h2 : c / (1 - c) < 2 * c - (2 * c) ^ 3 / 6 := by
        rw [div_lt_iff₀ (by linarith : 0 < 1 - c)]
        nlinarith only [hc_pos, hc, hcube]
      linarith only [h1, h2]
    by_contra hgt; push Not at hgt
    have hmono := Real.strictMonoOn_sin
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ :
        2 * c ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
      ⟨by linarith [abs_nonneg (Complex.arg q), Real.pi_pos], hq_arg_lt.le⟩
      hgt
    linarith only [hmono, hsin_2c, hsin_q]
  -- `w = q * z`, and `|arg q| + |arg z| < β + 2 * c ≤ π / 2 < π`, so `arg w = arg q + arg z`!
  have hw_eq : w = q * z := by dsimp only [q]; field_simp [hz_ne]
  have hsum_lt : |Complex.arg q + Complex.arg z| < β + 2 * c :=
    (abs_add_le _ _).trans_lt (by linarith)
  have hsum_Ioc : Complex.arg q + Complex.arg z ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hsum_lt
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_w : Complex.arg w = Complex.arg q + Complex.arg z := by
    rw [hw_eq]
    exact Complex.arg_mul hq_ne hz_ne hsum_Ioc
  have hw_arg_lt : |Complex.arg w| < β + 2 * c := by rw [harg_w]; exact hsum_lt
  have hw_re_pos : 0 < w.re := by
    have hw_ne : w ≠ 0 := by rw [hw_eq]; exact mul_ne_zero hq_ne hz_ne
    have hlt_pi2 : |Complex.arg w| < Real.pi / 2 := hw_arg_lt.trans_le hβ_hi
    have hcos : 0 < Real.cos (Complex.arg w) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt_pi2)
    have h1 := Complex.cos_arg hw_ne
    have h2 : w.re = ‖w‖ * Real.cos (Complex.arg w) := by
      rw [h1, mul_div_cancel₀ _ (norm_pos_iff.mpr hw_ne).ne']
    rw [h2]; exact mul_pos (norm_pos_iff.mpr hw_ne) hcos
  exact ⟨hw_re_pos, hw_arg_lt⟩

/-- Closed ball containment between nested polar sectors (`closedBall z (c * ‖z‖) ⊆ outer sector`). -/
private theorem cm1PolarSector_closedBall_subset {r_lo r_hi θ₀ β_in β_out c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 8) (hβ_hi : β_in + 2 * c ≤ β_out) (hβ_pi : β_out ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ cm1PolarSector (r_lo / (1 - c)) (r_hi / (1 + c)) θ₀ β_in) :
    closedBall z (c * ‖z‖) ⊆ cm1PolarSector r_lo r_hi θ₀ β_out := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1mc : 0 < 1 - c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  have hw_lo : r_lo < ‖w‖ := by
    have htri := norm_sub_norm_le z w
    rw [norm_sub_rev] at htri
    have hz_lo : r_lo < (1 - c) * ‖z‖ := by
      have := (div_lt_iff₀ h1mc).mp hz.1; linarith
    linarith
  have hw_hi : ‖w‖ < r_hi := by
    have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
    have hz_hi : (1 + c) * ‖z‖ < r_hi := by
      have := (lt_div_iff₀ h1pc).mp hz.2.1; linarith
    linarith
  have hdist_rot : ‖w * Complex.exp (-((θ₀ : ℂ) * I)) - z * Complex.exp (-((θ₀ : ℂ) * I))‖ ≤
      c * ‖z * Complex.exp (-((θ₀ : ℂ) * I))‖ := by
    rw [← sub_mul, cm1_norm_rot, cm1_norm_rot]; exact hw
  obtain ⟨hre, harg⟩ := cm1_polar_ball_angle_shift hc0 hc hz.2.2.1 hz.2.2.2
    (hβ_hi.trans hβ_pi) hdist_rot
  exact ⟨hw_lo, hw_hi, hre, harg.trans_le hβ_hi⟩

/-- **Sector `TrappedWalls`, `TrappedScale` (`r(z) = ‖z‖ / 64`), and smooth minimal graph data**
for a consecutive sheet pair `(v₁, v₂)` of a horizontal `AlmostFlatMultigraph` on
`barrierRegularLocus ctx.Q` over `U_sec = cm1PolarSector r_lo r_hi θ₀ (π / 3)`. -/
theorem cm1_spacer_sector_trapped_walls
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ} {r_lo r_hi α τ : ℝ} {m : ℕ}
    (hr_lo : 0 < r_lo) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 1600)
    (mg : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r_lo r_hi α m τ)
    (hgap : ∀ w ∈ almostFlatLogRegion r_lo r_hi α m,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_lo r_hi α m →
      |u (w + logarithmicGraphStep) - u w| ≤ (1 / 6400 : ℝ) * Real.exp w.re)
    (hheight : ∀ w ∈ almostFlatLogRegion r_lo r_hi α m,
      |u w| ≤ r_lo / 2 + τ * Real.exp w.re)
    (hRf : 2 * r_hi < ctx.Rf)
    {θ₀ : ℝ} (hθ_lo : α + Real.pi / 3 ≤ θ₀)
    (hθ_hi : θ₀ + 2 * Real.pi + Real.pi / 3 ≤ α + 2 * Real.pi * (m : ℝ)) :
    let U_sec := cm1PolarSector r_lo r_hi θ₀ (Real.pi / 3)
    let V_sec := cm1PolarSector ((8 / 7 : ℝ) * r_lo) ((8 / 9 : ℝ) * r_hi) θ₀ (Real.pi / 4)
    let v₁ : ℂ → ℝ := fun z => u (cm1SectorLog θ₀ z)
    let v₂ : ℂ → ℝ := fun z => u (cm1SectorLog θ₀ z + logarithmicGraphStep)
    TrappedWalls ctx.Y U_sec v₁ v₂ τ ∧
    TrappedScale ctx.Y U_sec v₁ v₂ V_sec (fun z => ‖z‖ / 64) ∧
    IsPreconnected V_sec ∧
    (∀ z ∈ U_sec, ContDiffAt ℝ ∞ v₁ z ∧ ContDiffAt ℝ ∞ v₂ z) ∧
    (∀ z ∈ U_sec, MinimalGraphEquation v₁ z ∧ MinimalGraphEquation v₂ z) ∧
    (∀ z ∈ U_sec,
      fderiv ℝ v₁ z 1 ^ 2 + fderiv ℝ v₁ z Complex.I ^ 2 ≤ 1 / 4 ∧
      fderiv ℝ v₂ z 1 ^ 2 + fderiv ℝ v₂ z Complex.I ^ 2 ≤ 1 / 4) := by
  intro U_sec V_sec v₁ v₂
  have hlog_mem₁ : ∀ z ∈ U_sec, cm1SectorLog θ₀ z ∈ almostFlatLogRegion r_lo r_hi α m := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := hr_lo.trans hz.1
    obtain ⟨ha1, ha2⟩ := abs_lt.mp hz.2.2.2
    refine ⟨by rw [cm1SectorLog_re]; exact Real.log_lt_log hr_lo hz.1,
      by rw [cm1SectorLog_re]; exact Real.log_lt_log hz_pos hz.2.1,
      by rw [cm1SectorLog_im]; linarith,
      by rw [cm1SectorLog_im]; linarith [Real.pi_pos]⟩
  have hlog_mem₂ : ∀ z ∈ U_sec,
      cm1SectorLog θ₀ z + logarithmicGraphStep ∈ almostFlatLogRegion r_lo r_hi α m := by
    intro z hz
    have h1 := hlog_mem₁ z hz
    obtain ⟨ha1, ha2⟩ := abs_lt.mp hz.2.2.2
    refine ⟨by simpa [logarithmicGraphStep] using h1.1,
      by simpa [logarithmicGraphStep] using h1.2.1,
      by simp [logarithmicGraphStep, cm1SectorLog_im]; linarith [Real.pi_pos],
      by simp [logarithmicGraphStep, cm1SectorLog_im]; linarith⟩
  have hsm : ∀ z ∈ U_sec, ContDiffAt ℝ ∞ v₁ z ∧ ContDiffAt ℝ ∞ v₂ z := by
    intro z hz
    have hL := cm1SectorLog_contDiffAt (θ₀ := θ₀) hz.2.2.1
    exact ⟨(mg.smooth _ (hlog_mem₁ z hz)).comp z hL,
      (mg.smooth _ (hlog_mem₂ z hz)).comp z (hL.add contDiffAt_const)⟩
  have hmin : ∀ z ∈ U_sec, MinimalGraphEquation v₁ z ∧ MinimalGraphEquation v₂ z := by
    intro z hz
    have hopen := cm1PolarSector_isOpen r_lo r_hi θ₀ (Real.pi / 3)
    have hL_sm : ContDiffAt ℝ 2 (cm1SectorLog θ₀) z :=
      (cm1SectorLog_contDiffAt (θ₀ := θ₀) hz.2.2.1).of_le (by norm_num)
    constructor
    · have hgerm : euclideanGraph v₁ =ᶠ[𝓝 z] (logarithmicGraph u) ∘ cm1SectorLog θ₀ := by
        filter_upwards [hopen.mem_nhds hz] with z' hz'
        have hexp := cm1SectorLog_exp hz'.2.2.1
        ext j; fin_cases j <;> simp [euclideanGraph, logarithmicGraph, v₁, hexp]
      have hre := minimal_surface_reparametrization (f := cm1SectorLog θ₀)
        ((logarithmicGraph_contDiffAt (mg.smooth _ (hlog_mem₁ z hz))).of_le (by norm_num))
        hL_sm (mg.minimal _ (hlog_mem₁ z hz))
      exact (euclideanGraph_zero_mean_curvature_iff ((hsm z hz).1.of_le (by norm_num))).mp
        (by rw [coordinateMeanCurvature_congr hgerm]; exact hre)
    · have hgerm : euclideanGraph v₂ =ᶠ[𝓝 z]
          (logarithmicGraph u) ∘ (fun z' => cm1SectorLog θ₀ z' + logarithmicGraphStep) := by
        filter_upwards [hopen.mem_nhds hz] with z' hz'
        have hexp : Complex.exp (cm1SectorLog θ₀ z' + logarithmicGraphStep) = z' := by
          rw [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by
            simp [logarithmicGraphStep], mul_one, cm1SectorLog_exp hz'.2.2.1]
        ext j; fin_cases j <;> simp [euclideanGraph, logarithmicGraph, v₂, hexp]
      have hL2_sm : ContDiffAt ℝ 2 (fun z' => cm1SectorLog θ₀ z' + logarithmicGraphStep) z :=
        hL_sm.add contDiffAt_const
      have hre := minimal_surface_reparametrization
        (f := fun z' => cm1SectorLog θ₀ z' + logarithmicGraphStep)
        ((logarithmicGraph_contDiffAt (mg.smooth _ (hlog_mem₂ z hz))).of_le (by norm_num))
        hL2_sm (mg.minimal _ (hlog_mem₂ z hz))
      exact (euclideanGraph_zero_mean_curvature_iff ((hsm z hz).2.of_le (by norm_num))).mp
        (by rw [coordinateMeanCurvature_congr hgerm]; exact hre)
  -- Gradient bound `|fderiv v_k z d| ≤ τ * ‖d‖` and `fderiv 1 ^ 2 + fderiv I ^ 2 ≤ τ ^ 2`.
  have hslope_core : ∀ (shift : ℂ)
      (hmem : ∀ z ∈ U_sec, cm1SectorLog θ₀ z + shift ∈ almostFlatLogRegion r_lo r_hi α m)
      (hre_sh : shift.re = 0),
      ∀ z ∈ U_sec,
        (∀ d : ℂ, |fderiv ℝ (fun z' => u (cm1SectorLog θ₀ z' + shift)) z d| ≤ τ * ‖d‖) ∧
        fderiv ℝ (fun z' => u (cm1SectorLog θ₀ z' + shift)) z 1 ^ 2 +
          fderiv ℝ (fun z' => u (cm1SectorLog θ₀ z' + shift)) z Complex.I ^ 2 ≤ 1 / 4 := by
    intro shift hmem hre_sh z hz
    set w := cm1SectorLog θ₀ z + shift
    have hw := hmem z hz
    have hz_pos : 0 < ‖z‖ := hr_lo.trans hz.1
    have hdu := (mg.smooth w hw).differentiableAt (by simp)
    have hL_d : HasFDerivAt (fun z' => cm1SectorLog θ₀ z' + shift)
        ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z :=
      (cm1SectorLog_hasFDerivAt hz.2.2.1).add_const shift
    have hfd_eq (d : ℂ) : fderiv ℝ (fun z' => u (cm1SectorLog θ₀ z' + shift)) z d =
        fderiv ℝ u w (d * z⁻¹) := by
      have hcomp := (hdu.hasFDerivAt.comp z hL_d).fderiv
      have := congrArg (fun L : ℂ →L[ℝ] ℝ => L d) hcomp
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul] using this
    have hg := mg.gradient w hw
    have hw_re : w.re = Real.log ‖z‖ := by
      dsimp only [w]; rw [add_re, cm1SectorLog_re, hre_sh, add_zero]
    have hexp_sq : Real.exp (2 * w.re) = ‖z‖ ^ 2 := by
      rw [hw_re, show 2 * Real.log ‖z‖ = Real.log ‖z‖ + Real.log ‖z‖ by ring, Real.exp_add,
        Real.exp_log hz_pos, sq]
    rw [hexp_sq] at hg
    have hdir : ∀ d : ℂ, |fderiv ℝ (fun z' => u (cm1SectorLog θ₀ z' + shift)) z d| ≤ τ * ‖d‖ := by
      intro d
      rw [hfd_eq d]
      set k : ℂ := d * z⁻¹
      have hexp := real_linear_complex_expansion (fderiv ℝ u w) k
      simp only [smul_eq_mul] at hexp
      rw [hexp]
      apply abs_le_of_sq_le_sq _ (by positivity)
      have hksq : k.re ^ 2 + k.im ^ 2 = ‖k‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hknorm : ‖k‖ * ‖z‖ = ‖d‖ := by
        dsimp only [k]; rw [norm_mul, norm_inv, mul_assoc, inv_mul_cancel₀ hz_pos.ne', mul_one]
      have hcs : (k.re * fderiv ℝ u w 1 + k.im * fderiv ℝ u w I) ^ 2 ≤
          ‖k‖ ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
        rw [← hksq]; nlinarith only [sq_nonneg (k.re * fderiv ℝ u w I - k.im * fderiv ℝ u w 1)]
      have hmul : ‖k‖ ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) ≤ (τ * ‖d‖) ^ 2 := by
        calc ‖k‖ ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2)
            ≤ ‖k‖ ^ 2 * (τ ^ 2 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
          _ = (τ * (‖k‖ * ‖z‖)) ^ 2 := by ring
          _ = (τ * ‖d‖) ^ 2 := by rw [hknorm]
      exact hcs.trans hmul
    refine ⟨hdir, ?_⟩
    have h1 := hdir 1; simp only [norm_one, mul_one] at h1
    have hI := hdir I; simp only [norm_I, mul_one] at hI
    have hs1 : fderiv ℝ (fun z' => u (cm1SectorLog θ₀ z' + shift)) z 1 ^ 2 ≤ τ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsI : fderiv ℝ (fun z' => u (cm1SectorLog θ₀ z' + shift)) z I ^ 2 ≤ τ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
    nlinarith only [hs1, hsI, hτ0, hτ]
  have hslope₁ : ∀ z ∈ U_sec,
      (∀ d : ℂ, |fderiv ℝ v₁ z d| ≤ τ * ‖d‖) ∧
      fderiv ℝ v₁ z 1 ^ 2 + fderiv ℝ v₁ z Complex.I ^ 2 ≤ 1 / 4 := by
    simpa only [add_zero] using hslope_core 0 (fun z hz => by simpa using hlog_mem₁ z hz) (by simp)
  have hslope₂ := hslope_core logarithmicGraphStep hlog_mem₂ (by simp [logarithmicGraphStep])
  have hlip : ∀ x ρ, closedBall x ρ ⊆ U_sec → ∀ z ∈ closedBall x ρ,
      |v₁ z - v₁ x| ≤ τ * ‖z - x‖ ∧ |v₂ z - v₂ x| ≤ τ * ‖z - x‖ := by
    intro x ρ hsub z hz
    by_cases hρ : ρ < 0
    · exfalso; rw [mem_closedBall] at hz; linarith [dist_nonneg (x := z) (y := x)]
    have hx : x ∈ closedBall x ρ := mem_closedBall_self (not_lt.mp hρ)
    constructor
    · have hbd := (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le
        (f := v₁) (fun y hy => ((hsm y (hsub hy)).1.differentiableAt (by simp)))
        (fun y hy => ContinuousLinearMap.opNorm_le_bound _ hτ0 fun d => by
          simpa only [Real.norm_eq_abs] using (hslope₁ y (hsub hy)).1 d) hx hz
      simpa only [Real.norm_eq_abs] using hbd
    · have hbd := (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le
        (f := v₂) (fun y hy => ((hsm y (hsub hy)).2.differentiableAt (by simp)))
        (fun y hy => ContinuousLinearMap.opNorm_le_bound _ hτ0 fun d => by
          simpa only [Real.norm_eq_abs] using (hslope₂ y (hsub hy)).1 d) hx hz
      simpa only [Real.norm_eq_abs] using hbd
  have hlower : ∀ z ∈ U_sec, ∃ a ∈ ball (0 : ℂ) 1, ctx.F a = wallGraphPoint v₁ z := by
    intro z hz
    refine ⟨(Ψ (cm1SectorLog θ₀ z) : ℂ), barrierRegularLocus_inside ctx.Q (Ψ (cm1SectorLog θ₀ z)).2, ?_⟩
    have hgr : regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ₀ z)) =
        logarithmicGraph u (cm1SectorLog θ₀ z) := by
      simpa using mg.graph _ (hlog_mem₁ z hz)
    change regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ₀ z)) = wallGraphPoint v₁ z
    rw [hgr]
    ext j; fin_cases j <;> simp [logarithmicGraph, wallGraphPoint, v₁, cm1SectorLog_exp hz.2.2.1]
  have hupper : ∀ z ∈ U_sec, ∃ a ∈ ball (0 : ℂ) 1, ctx.F a = wallGraphPoint v₂ z := by
    intro z hz
    refine ⟨(Ψ (cm1SectorLog θ₀ z + logarithmicGraphStep) : ℂ),
      barrierRegularLocus_inside ctx.Q (Ψ (cm1SectorLog θ₀ z + logarithmicGraphStep)).2, ?_⟩
    have hgr : regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ₀ z + logarithmicGraphStep)) =
        logarithmicGraph u (cm1SectorLog θ₀ z + logarithmicGraphStep) := by
      simpa using mg.graph _ (hlog_mem₂ z hz)
    change regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ₀ z + logarithmicGraphStep)) = wallGraphPoint v₂ z
    rw [hgr]
    have hexp : Complex.exp (cm1SectorLog θ₀ z + logarithmicGraphStep) = z := by
      rw [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by
        simp [logarithmicGraphStep], mul_one, cm1SectorLog_exp hz.2.2.1]
    ext j; fin_cases j <;> simp [logarithmicGraph, wallGraphPoint, v₂, hexp]
  have hwalls : TrappedWalls ctx.Y U_sec v₁ v₂ τ :=
    TrappedWalls.of_disk_walls ctx.continuousY ctx.regularY ctx.minimalY
      (cm1PolarSector_isOpen _ _ _ _)
      (fun z hz => (hsm z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (hsm z hz).2.continuousAt.continuousWithinAt)
      hτ hlip hlower hupper ctx.avoid
  have hmargin : ∀ x ∈ V_sec, closedBall x (8 * (‖x‖ / 64)) ⊆ U_sec := by
    intro x hx
    have h8 : 8 * (‖x‖ / 64) = (1 / 8 : ℝ) * ‖x‖ := by ring
    rw [h8]
    have hx' : x ∈ cm1PolarSector (r_lo / (1 - 1 / 8)) (r_hi / (1 + 1 / 8)) θ₀ (Real.pi / 4) := by
      have h1 : r_lo / (1 - (1 / 8 : ℝ)) = (8 / 7 : ℝ) * r_lo := by ring
      have h2 : r_hi / (1 + (1 / 8 : ℝ)) = (8 / 9 : ℝ) * r_hi := by ring
      rwa [h1, h2]
    exact cm1PolarSector_closedBall_subset (by norm_num) le_rfl
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_pos]) hx'
  have hV_sub_U : V_sec ⊆ U_sec := fun x hx =>
    hmargin x hx (mem_closedBall_self (by positivity))
  have hscale : TrappedScale ctx.Y U_sec v₁ v₂ V_sec (fun z => ‖z‖ / 64) :=
    { continuousR := (continuous_norm.div_const 64).continuousOn
      positive := fun x hx => div_pos (lt_trans (by linarith) hx.1) (by norm_num)
      margin := hmargin
      thin := fun x hx => by
        have h1 := hgap _ (hlog_mem₁ x (hV_sub_U hx)) (hlog_mem₂ x (hV_sub_U hx))
        have hx_pos : 0 < ‖x‖ := lt_trans (by linarith) hx.1
        rw [cm1SectorLog_re, Real.exp_log hx_pos] at h1
        change |v₂ x - v₁ x| ≤ (‖x‖ / 64) / 100
        linarith only [h1]
      proper := trappedScale_proper_of_proper ctx.properY fun x hx P hP => by
        apply ctx.roomO
        have hx_pos : 0 < ‖x‖ := lt_trans (by linarith) hx.1
        have hmid_le : ‖coordinateToEuclidean (wallMidpoint v₁ v₂ x)‖ ≤
            ‖x‖ + (r_lo / 2 + τ * ‖x‖) := by
          have hb := physical_norm_le_radius_add_height (wallMidpoint v₁ v₂ x)
          have hrad : catenoidSpatialRadius (wallMidpoint v₁ v₂ x) = ‖x‖ := by
            change ‖spatialGraphProjection 0 1 (wallMidpoint v₁ v₂ x)‖ = ‖x‖
            rw [spatialGraphProjection_wallMidpoint]
          have h1 := hheight _ (hlog_mem₁ x (hV_sub_U hx))
          have h2 := hheight _ (hlog_mem₂ x (hV_sub_U hx))
          rw [cm1SectorLog_re, Real.exp_log hx_pos] at h1
          have hre2 : (cm1SectorLog θ₀ x + logarithmicGraphStep).re = Real.log ‖x‖ := by
            simp [cm1SectorLog_re, logarithmicGraphStep]
          rw [hre2, Real.exp_log hx_pos] at h2
          have hht : |(wallMidpoint v₁ v₂ x) 2| ≤ r_lo / 2 + τ * ‖x‖ := by
            rw [wallMidpoint_height, abs_le]
            rw [abs_le] at h1 h2
            exact ⟨by linarith, by linarith⟩
          rw [hrad] at hb; linarith
        have htri : ‖coordinateToEuclidean P‖ ≤
            ‖coordinateToEuclidean (P - wallMidpoint v₁ v₂ x)‖ +
              ‖coordinateToEuclidean (wallMidpoint v₁ v₂ x)‖ := by
          simpa only [map_sub, sub_add_cancel] using
            norm_add_le (coordinateToEuclidean (P - wallMidpoint v₁ v₂ x))
              (coordinateToEuclidean (wallMidpoint v₁ v₂ x))
        have hx_hi : ‖x‖ < (8 / 9 : ℝ) * r_hi := hx.2.1
        have hr_lo_hi : r_lo < r_hi := by linarith [hx.1, hx.2.1]
        have hτx : τ * ‖x‖ ≤ (1 / 1600 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right hτ hx_pos.le
        change ‖coordinateToEuclidean (P - wallMidpoint v₁ v₂ x)‖ ≤ 8 * (‖x‖ / 64) at hP
        linarith only [htri, hP, hmid_le, hτx, hx_hi, hr_lo_hi, hRf, hr_lo] }
  have hconn : IsPreconnected V_sec :=
    cm1PolarSector_isPreconnected (by linarith) (by positivity) (by linarith [Real.pi_pos])
  exact ⟨hwalls, hscale, hconn, hsm, hmin, fun z hz => ⟨(hslope₁ z hz).2, (hslope₂ z hz).2⟩⟩

/-! ## 3. Node H6: Strict sheet ordering, radial Harnack, and `(II.2.14)` sublinear growth -/

/-- Helper: rotating the log-polar coordinate vertically by `i * θ_c` preserves
`SublinearSepMinimalGraph`. -/
private theorem cm1_sublinearSepMinimalGraph_shift_im {u : ℂ → ℝ} {Ω Ω' : Set ℂ} {θ_c : ℝ}
    (hg : SublinearSepMinimalGraph u Ω)
    (hmaps : MapsTo (fun z : ℂ => z + (θ_c : ℂ) * I) Ω' Ω) :
    SublinearSepMinimalGraph (fun z => u (z + (θ_c : ℂ) * I)) Ω' := by
  let c : ℝ := Real.cos θ_c
  let s : ℝ := Real.sin θ_c
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ_c
  -- Orthogonal rotation around the `x₃`-axis by `-θ_c` sending `(e^{z+iθ_c}, u)` to `(e^z, u)`.
  let rotE : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ({ toFun := fun v => ![c * v 0 + s * v 1, -s * v 0 + c * v 1, v 2]
       invFun := fun v => ![c * v 0 - s * v 1, s * v 0 + c * v 1, v 2]
       map_add' := fun x y => by ext j; fin_cases j <;> simp <;> ring
       map_smul' := fun r x => by ext j; fin_cases j <;> simp <;> ring
       left_inv := fun v => by
         ext j; fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
         · linear_combination v 0 * hcs
         · linear_combination v 1 * hcs
       right_inv := fun v => by
         ext j; fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
         · linear_combination v 0 * hcs
         · linear_combination v 1 * hcs } : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hrotE_apply (v : Fin 3 → ℝ) :
      rotE v = ![c * v 0 + s * v 1, -s * v 0 + c * v 1, v 2] := rfl
  have horth : ∀ x y : Fin 3 → ℝ, rotE x ⬝ᵥ rotE y = x ⬝ᵥ y := by
    intro x y
    rw [hrotE_apply, hrotE_apply]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (x 0 * y 0 + x 1 * y 1) * hcs
  have hlg_eq : logarithmicGraph (fun z => u (z + (θ_c : ℂ) * I)) =
      fun z => rotE (logarithmicGraph u (z + (θ_c : ℂ) * I)) := by
    funext z
    rw [hrotE_apply]
    have hexp : Complex.exp (z + (θ_c : ℂ) * I) = Complex.exp z * (⟨c, s⟩ : ℂ) := by
      rw [Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp [c, Complex.exp_ofReal_mul_I_re]
      · simp [s, Complex.exp_ofReal_mul_I_im]
    ext j; fin_cases j
    · simp [logarithmicGraph, hexp]
      linear_combination -(Complex.exp z).re * hcs
    · simp [logarithmicGraph, hexp]
      linear_combination -(Complex.exp z).im * hcs
    · simp [logarithmicGraph]
  refine ⟨fun z hz => (hg.smooth _ (hmaps hz)).comp z (contDiffAt_id.add contDiffAt_const), ?_, ?_⟩
  · intro z hz
    have hmin1 := coordinate_minimal_orthogonal_affine rotE horth 0 (hg.minimal _ (hmaps hz))
    have hmin2 : coordinateMeanCurvature (rotE ∘ logarithmicGraph u) (z + (θ_c : ℂ) * I) = 0 := by
      simpa only [zero_add, Function.comp_def] using hmin1
    have hsm : ContDiffAt ℝ 2 (rotE ∘ logarithmicGraph u) (z + (θ_c : ℂ) * I) :=
      ((rotE.contDiff (n := ∞)).contDiffAt.comp _
        (logarithmicGraph_contDiffAt (hg.smooth _ (hmaps hz)))).of_le (by norm_num)
    have hshift_sm : ContDiffAt ℝ 2 (fun w : ℂ => w + (θ_c : ℂ) * I) z :=
      (contDiffAt_id (n := (2 : WithTop ℕ∞))).add contDiffAt_const
    have hre := minimal_surface_reparametrization (f := fun w : ℂ => w + (θ_c : ℂ) * I)
      hsm hshift_sm hmin2
    rw [hlg_eq]
    exact hre
  · intro z hz
    have hdu := (hg.smooth _ (hmaps hz)).differentiableAt (by simp)
    have hfd : fderiv ℝ (fun z' => u (z' + (θ_c : ℂ) * I)) z = fderiv ℝ u (z + (θ_c : ℂ) * I) := by
      have hsh : HasFDerivAt (fun z' : ℂ => z' + (θ_c : ℂ) * I) (ContinuousLinearMap.id ℝ ℂ) z :=
        (hasFDerivAt_id z).add_const ((θ_c : ℂ) * I)
      have h1 := (hdu.hasFDerivAt.comp z hsh).fderiv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1
    rw [hfd]
    have hre : (z + (θ_c : ℂ) * I).re = z.re := by simp
    rw [← hre]
    exact hg.gradient _ (hmaps hz)

private lemma cm1_spacer_corII37_anchor_gap
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_g u_M : ℂ → ℝ}
    {r₂ r_E R₂ α Ω₁ w_ext δ₀ : ℝ} {m₀ k_M m : ℕ}
    (hr₂ : 0 < r₂) (h2r₂ : 2 * r₂ ≤ r_E) (hrER₂ : r_E ≤ R₂)
    (hΩ₁12 : 12 < Ω₁) (h4Ω₁rE : 4 * Ω₁ * r_E < R₂) (hω8 : 8 < w_ext)
    (hkMm : k_M + m ≤ m₀)
    (hord_g : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + logarithmicGraphStep))
    (hgap_g : ∀ θ : ℝ, α < θ → θ < α + 2 * Real.pi →
      ∀ t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂,
        u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
          u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ δ₀ * R₂)
    (hmg_M : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ (w_ext * R₂)
      (α + 2 * Real.pi * (k_M : ℝ)) m spacerKappaPrime)
    (hagree_M : ∀ w ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_M : ℝ)) m,
      Ψ_M w = Ψ_g w ∧ u_M w = u_g w) :
    ∀ θ : ℝ, α + 2 * Real.pi * (k_M : ℝ) < θ →
      θ + 2 * Real.pi < α + 2 * Real.pi * (k_M : ℝ) + 2 * Real.pi * (m : ℝ) →
      u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
        u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I) ≤ δ₀ * R₂ := by
  set α_M : ℝ := α + 2 * Real.pi * (k_M : ℝ)
  have hR₂_pos : 0 < R₂ := by linarith
  intro θ hθ_lo hθ_hi
  have hstep_le : ∀ (t θ₁ : ℝ), t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂ →
      α_M < θ₁ → θ₁ + 2 * Real.pi < α_M + 2 * Real.pi * (m : ℝ) →
      (∃ (j : ℕ) (θ₀ : ℝ), j + 1 < m₀ ∧ α < θ₀ ∧ θ₀ < α + 2 * Real.pi ∧
        θ₁ = θ₀ + 2 * Real.pi * (j : ℝ)) →
      u_M ((Real.log t : ℂ) + (θ₁ : ℂ) * I + logarithmicGraphStep) -
        u_M ((Real.log t : ℂ) + (θ₁ : ℂ) * I) ≤ δ₀ * R₂ := by
    rintro t θ₁ ht hlo hhi ⟨j, θ₀, hj, hθ0_lo, hθ0_hi, rfl⟩
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    have hr2_lt_t : r₂ < t := by
      have h1 : 4 * Ω₁ * r₂ < R₂ := by
        have : r₂ ≤ r_E := by linarith
        nlinarith only [h4Ω₁rE, this, hΩ₁12]
      nlinarith only [h1, hΩ₁12, hr₂, ht.1]
    have hw1_M : (Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * I ∈
        almostFlatLogRegion r₂ R₂ α_M m := by
      refine ⟨by simp [Real.log_lt_log hr₂ hr2_lt_t], by simp [Real.log_lt_log ht_pos ht.2],
        by simp; exact hlo, by simp; linarith [Real.pi_pos]⟩
    have hw2_M : (Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * I +
        logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α_M m := by
      refine ⟨by simp [logarithmicGraphStep, Real.log_lt_log hr₂ hr2_lt_t],
        by simp [logarithmicGraphStep, Real.log_lt_log ht_pos ht.2],
        by simp [logarithmicGraphStep]; linarith [Real.pi_pos],
        by simp [logarithmicGraphStep]; exact hhi⟩
    rw [(hagree_M _ hw1_M).2, (hagree_M _ hw2_M).2]
    have hmono : ∀ (a b : ℕ), a ≤ b → b < m₀ →
        u_g ((Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * (a : ℝ) : ℝ) : ℂ) * I) ≤
          u_g ((Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) * I) := by
      intro a b hab hb
      induction b with
      | zero =>
        have : a = 0 := Nat.le_zero.mp hab
        subst this; exact le_rfl
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hle_n : a ≤ n := Nat.lt_succ_iff.mp hlt
          have hstep : ((Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I) +
              logarithmicGraphStep =
              (Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I := by
            unfold logarithmicGraphStep; push_cast; ring
          have hwn : (Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I ∈
              almostFlatLogRegion r₂ R₂ α m₀ := by
            have hnm : n + 1 ≤ m₀ := Nat.le_of_lt hb
            have hnmR : (n : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hnm
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            refine ⟨by simp [Real.log_lt_log hr₂ hr2_lt_t], by simp [Real.log_lt_log ht_pos ht.2],
              by simp; nlinarith only [hθ0_lo, Real.pi_pos, hn0],
              by simp; nlinarith only [hθ0_hi, Real.pi_pos, hnmR]⟩
          have hwn1 : (Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I ∈
              almostFlatLogRegion r₂ R₂ α m₀ := by
            have hnm1 : n + 2 ≤ m₀ := hb
            have hnm1R : (n : ℝ) + 2 ≤ (m₀ : ℝ) := by exact_mod_cast hnm1
            have hn10 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
            refine ⟨by simp [Real.log_lt_log hr₂ hr2_lt_t], by simp [Real.log_lt_log ht_pos ht.2],
              by simp; nlinarith only [hθ0_lo, Real.pi_pos, hn10],
              by simp; nlinarith only [hθ0_hi, Real.pi_pos, hnm1R]⟩
          have hlt_step := hord_g _ hwn (by rwa [hstep])
          rw [hstep] at hlt_step
          exact (ih hle_n (Nat.lt_of_succ_lt hb)).trans hlt_step.le
    have hlo_le := hmono 0 j (Nat.zero_le j) (by omega)
    have hhi_le := hmono (j + 1) (m₀ - 1) (by omega) (by omega)
    have htop_gap := hgap_g θ₀ hθ0_lo hθ0_hi t ht
    have heq_step : (Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * I +
        logarithmicGraphStep =
        (Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I := by
      unfold logarithmicGraphStep; push_cast; ring
    rw [heq_step]
    have h0eq : θ₀ + 2 * Real.pi * ((0 : ℕ) : ℝ) = θ₀ := by simp
    rw [h0eq] at hlo_le
    linarith only [hlo_le, hhi_le, htop_gap]
  set wStar : ℂ := (Real.log R₂ : ℂ) + (θ : ℂ) * I
  have hwStar1 : wStar ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m := by
    have hr2_lt : r₂ < R₂ := by linarith
    have hR2_lt : R₂ < w_ext * R₂ := by nlinarith only [hω8, hR₂_pos]
    refine ⟨by simp [wStar, Real.log_lt_log hr₂ hr2_lt],
      by simp [wStar, Real.log_lt_log hR₂_pos hR2_lt],
      by simp [wStar]; exact hθ_lo,
      by simp [wStar]; linarith [Real.pi_pos]⟩
  have hwStar2 : wStar + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m := by
    have hr2_lt : r₂ < R₂ := by linarith
    have hR2_lt : R₂ < w_ext * R₂ := by nlinarith only [hω8, hR₂_pos]
    refine ⟨by simp [wStar, logarithmicGraphStep, Real.log_lt_log hr₂ hr2_lt],
      by simp [wStar, logarithmicGraphStep, Real.log_lt_log hR₂_pos hR2_lt],
      by simp [wStar, logarithmicGraphStep]; linarith [Real.pi_pos],
      by simp [wStar, logarithmicGraphStep]; exact hθ_hi⟩
  have hcont : ContinuousAt (fun w => u_M (w + logarithmicGraphStep) - u_M w) wStar := by
    have h1 : ContinuousAt (fun w => u_M (w + logarithmicGraphStep)) wStar :=
      (hmg_M.smooth _ hwStar2).continuousAt.comp (f := fun w => w + logarithmicGraphStep)
        (continuousAt_id.add continuousAt_const)
    exact h1.sub (hmg_M.smooth _ hwStar1).continuousAt
  by_contra hgt; push Not at hgt
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hcont
    ((u_M (wStar + logarithmicGraphStep) - u_M wStar - δ₀ * R₂) / 2) (by linarith)
  have hlog_cont : ContinuousAt Real.log R₂ := Real.continuousAt_log hR₂_pos.ne'
  obtain ⟨δt, hδt_pos, hδt⟩ := Metric.continuousAt_iff.mp hlog_cont (η / 2) (by linarith)
  set t : ℝ := R₂ - min (δt / 2) (R₂ / 8)
  have ht_Ioo : t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂ :=
    ⟨by dsimp only [t]; linarith [min_le_right (δt / 2) (R₂ / 8)],
     by dsimp only [t]; linarith [lt_min (half_pos hδt_pos) (by positivity : (0 : ℝ) < R₂ / 8)]⟩
  have hlog_dist : |Real.log t - Real.log R₂| < η / 2 := by
    have h1 : dist t R₂ < δt := by
      rw [Real.dist_eq, abs_lt]
      have hmin1 := min_le_left (δt / 2) (R₂ / 8)
      have hmin0 : 0 < min (δt / 2) (R₂ / 8) := lt_min (half_pos hδt_pos) (by positivity)
      dsimp only [t]; constructor <;> linarith
    simpa [Real.dist_eq] using hδt h1
  set margin_θ : ℝ := min (η / 2) (min ((θ - α_M) / 2)
    (min ((α_M + 2 * Real.pi * (m : ℝ) - (θ + 2 * Real.pi)) / 2) (Real.pi / 4)))
  have hmθ_pos : 0 < margin_θ :=
    lt_min (half_pos hη_pos) (lt_min (by linarith) (lt_min (by linarith) (by positivity)))
  let θ_a := θ + margin_θ / 2
  let θ_b := θ + margin_θ / 3
  have hnot_both : (∀ k : ℤ, θ_a ≠ α + 2 * Real.pi * (k : ℝ)) ∨
      (∀ k : ℤ, θ_b ≠ α + 2 * Real.pi * (k : ℝ)) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := hboth
    have hdiff : 2 * Real.pi * ((ka - kb : ℤ) : ℝ) = margin_θ / 6 := by
      push_cast; dsimp only [θ_a, θ_b] at hka hkb; linarith
    have hm_le : margin_θ ≤ Real.pi / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos_int : (0 : ℝ) < ((ka - kb : ℤ) : ℝ) := by nlinarith only [Real.pi_pos, hdiff, hmθ_pos]
    have hlt_one : ((ka - kb : ℤ) : ℝ) < 1 := by nlinarith only [Real.pi_pos, hdiff, hm_le]
    have h1 : (0 : ℤ) < ka - kb := by exact_mod_cast hpos_int
    have h2 : ka - kb < (1 : ℤ) := by exact_mod_cast hlt_one
    omega
  obtain ⟨θ₁, hθ1_dist, hθ1_notZ⟩ : ∃ θ₁ : ℝ, |θ₁ - θ| < margin_θ ∧
      ∀ k : ℤ, θ₁ ≠ α + 2 * Real.pi * (k : ℝ) := by
    rcases hnot_both with ha | hb
    · exact ⟨θ_a, by dsimp only [θ_a]; rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith, ha⟩
    · exact ⟨θ_b, by dsimp only [θ_b]; rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith, hb⟩
  have hθ1_lo : α_M < θ₁ := by
    have hm1 : margin_θ ≤ (θ - α_M) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(abs_lt.mp hθ1_dist).1]
  have hθ1_hi : θ₁ + 2 * Real.pi < α_M + 2 * Real.pi * (m : ℝ) := by
    have hm2 : margin_θ ≤ (α_M + 2 * Real.pi * (m : ℝ) - (θ + 2 * Real.pi)) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp hθ1_dist).2]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hθ1_gt_α : α < θ₁ := by
    have hkM0 : (0 : ℝ) ≤ (k_M : ℝ) := Nat.cast_nonneg k_M
    have : α ≤ α_M := by dsimp only [α_M]; nlinarith only [Real.pi_pos, hkM0]
    linarith only [this, hθ1_lo]
  let j : ℕ := ⌊(θ₁ - α) / (2 * Real.pi)⌋₊
  let θ₀ : ℝ := θ₁ - 2 * Real.pi * (j : ℝ)
  have hj_le : (j : ℝ) ≤ (θ₁ - α) / (2 * Real.pi) := Nat.floor_le (div_nonneg (by linarith) h2pi.le)
  have hj_gt : (θ₁ - α) / (2 * Real.pi) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hθ0_ge : α ≤ θ₀ := by
    have h1 := (le_div_iff₀ h2pi).mp hj_le
    dsimp only [θ₀]; linarith
  have hθ0_ne : θ₀ ≠ α := fun h0 => hθ1_notZ (j : ℤ) (by dsimp only [θ₀] at h0; push_cast; linarith)
  have hθ0_lo : α < θ₀ := lt_of_le_of_ne hθ0_ge hθ0_ne.symm
  have hθ0_hi : θ₀ < α + 2 * Real.pi := by
    have h1 := (div_lt_iff₀ h2pi).mp hj_gt
    dsimp only [θ₀]; linarith
  have hj_lt : j + 1 < m₀ := by
    have h1 : θ₁ + 2 * Real.pi < α + 2 * Real.pi * (m₀ : ℝ) := by
      have hkMmR : (k_M : ℝ) + (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hkMm
      dsimp only [α_M] at hθ1_hi
      nlinarith only [Real.pi_pos, hkMmR, hθ1_hi]
    have h2 : ((j + 1 : ℕ) : ℝ) < (m₀ : ℝ) := by
      have hθ0_def : θ₀ = θ₁ - 2 * Real.pi * (j : ℝ) := rfl
      push_cast; nlinarith only [hθ0_lo, h1, Real.pi_pos, hθ0_def]
    exact_mod_cast h2
  have hle_t := hstep_le t θ₁ ht_Ioo hθ1_lo hθ1_hi
    ⟨j, θ₀, hj_lt, hθ0_lo, hθ0_hi, by dsimp only [θ₀]; ring⟩
  have hw_dist : dist ((Real.log t : ℂ) + (θ₁ : ℂ) * I) wStar < η := by
    rw [dist_eq_norm]
    have hsub : ((Real.log t : ℂ) + (θ₁ : ℂ) * I) - wStar =
        ((Real.log t - Real.log R₂ : ℝ) : ℂ) + ((θ₁ - θ : ℝ) : ℂ) * I := by
      dsimp only [wStar]; push_cast; ring
    rw [hsub]
    have htri := norm_add_le ((Real.log t - Real.log R₂ : ℝ) : ℂ) (((θ₁ - θ : ℝ) : ℂ) * I)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_I, mul_one] at htri
    have hmη : margin_θ ≤ η / 2 := min_le_left _ _
    linarith only [htri, hlog_dist, hθ1_dist, hmη]
  have hval_close := hη_ball hw_dist
  rw [Real.dist_eq, abs_lt] at hval_close
  dsimp only [wStar] at hval_close hgt
  linarith only [hval_close.1, hle_t, hgt]

private lemma cm1_spacer_corII37_sector_order
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_g u_M : ℂ → ℝ}
    {r₂ r_E R₂ α Ω₁ N_eff δ δ_p : ℝ} {m₀ k_M m : ℕ}
    (hr₂ : 0 < r₂) (h2r₂ : 2 * r₂ ≤ r_E) (hrER₂ : r_E ≤ R₂)
    (hΩ₁12 : 12 < Ω₁) (hNeff0 : 0 ≤ N_eff)
    (hΩ₀R₂ : spacerCorII37Omega0 Ω₁ N_eff * r_E < R₂)
    (hRf_2ω : 2 * ((2 * Real.exp N_eff) * R₂) < ctx.Rf)
    (hkMm : k_M + m ≤ m₀)
    (hmg_M : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ ((2 * Real.exp N_eff) * R₂)
      (α + 2 * Real.pi * (k_M : ℝ)) m spacerKappaPrime)
    (hagree_M : ∀ w ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_M : ℝ)) m,
      Ψ_M w = Ψ_g w ∧ u_M w = u_g w)
    (hgap_M : ∀ w ∈ almostFlatLogRegion r₂ ((2 * Real.exp N_eff) * R₂)
        (α + 2 * Real.pi * (k_M : ℝ)) m,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ ((2 * Real.exp N_eff) * R₂)
        (α + 2 * Real.pi * (k_M : ℝ)) m →
      |u_M (w + logarithmicGraphStep) - u_M w| ≤ (1 / 6400 : ℝ) * Real.exp w.re)
    (hht_M : ∀ w ∈ almostFlatLogRegion r₂ ((2 * Real.exp N_eff) * R₂)
        (α + 2 * Real.pi * (k_M : ℝ)) m,
      |u_M w| ≤ r₂ / 2 + spacerKappaPrime * Real.exp w.re)
    (hpres_g : CM1SpacerVerticalPresence ctx u_g r₂ r_E α m₀)
    (hanchor_R₂ : ∀ θ : ℝ, α + 2 * Real.pi * (k_M : ℝ) < θ →
      θ + 2 * Real.pi < α + 2 * Real.pi * (k_M : ℝ) + 2 * Real.pi * (m : ℝ) →
      u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
        u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I) ≤ spacerCorII37Delta0 δ δ_p N_eff * R₂)
    {θ₀ : ℝ}
    (hθ₀_lo : α + 2 * Real.pi * (k_M : ℝ) + Real.pi / 3 ≤ θ₀)
    (hθ₀_hi : θ₀ + 2 * Real.pi + Real.pi / 3 ≤
      α + 2 * Real.pi * (k_M : ℝ) + 2 * Real.pi * (m : ℝ)) :
    (∀ t ∈ Ioo (Real.log ((8 / 7 : ℝ) * r₂)) (Real.log ((8 / 9 : ℝ) * (2 * Real.exp N_eff) * R₂)),
      u_M ((t : ℂ) + (θ₀ : ℂ) * I) < u_M ((t : ℂ) + (θ₀ : ℂ) * I + logarithmicGraphStep)) ∧
    (∀ t ∈ Icc (Real.log R₂ - N_eff) (Real.log R₂ + N_eff),
      0 < u_M ((t : ℂ) + (θ₀ : ℂ) * I + logarithmicGraphStep) - u_M ((t : ℂ) + (θ₀ : ℂ) * I) ∧
      u_M ((t : ℂ) + (θ₀ : ℂ) * I + logarithmicGraphStep) - u_M ((t : ℂ) + (θ₀ : ℂ) * I) ≤
        δ_p * R₂ / (10001 / 10000 : ℝ)) := by
  set α_M : ℝ := α + 2 * Real.pi * (k_M : ℝ)
  set w_ext : ℝ := 2 * Real.exp N_eff
  have hr_E_pos : 0 < r_E := by linarith
  have hR₂_pos : 0 < R₂ := by linarith
  have hw_ext_ge2 : 2 ≤ w_ext := by
    have h1 : 1 ≤ Real.exp N_eff := Real.one_le_exp hNeff0
    dsimp only [w_ext]; linarith
  have hκp0 : 0 ≤ spacerKappaPrime := spacerKappaPrime_pos.le
  obtain ⟨hwalls, hscale, hconn, hsm, hmin, hgrad⟩ :=
    cm1_spacer_sector_trapped_walls ctx hr₂ hκp0 spacerKappaPrime_le_r1 hmg_M hgap_M hht_M
      hRf_2ω hθ₀_lo hθ₀_hi
  set U_sec := cm1PolarSector r₂ (w_ext * R₂) θ₀ (Real.pi / 3)
  set V_sec := cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * (w_ext * R₂)) θ₀ (Real.pi / 4)
  set v₁ : ℂ → ℝ := fun z => u_M (cm1SectorLog θ₀ z)
  set v₂ : ℂ → ℝ := fun z => u_M (cm1SectorLog θ₀ z + logarithmicGraphStep)
  set r_mid : ℝ := (3 / 2 : ℝ) * r₂
  set p₀ : ℂ := ((r_mid : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I)
  have hr_mid_pos : 0 < r_mid := by dsimp only [r_mid]; linarith
  have hr2_lt_mid : r₂ < r_mid := by dsimp only [r_mid]; linarith
  have hr_mid_hi : r_mid < r_E := by dsimp only [r_mid]; linarith
  have hp₀_rot : p₀ * Complex.exp (-((θ₀ : ℂ) * I)) = ((r_mid : ℝ) : ℂ) := by
    dsimp only [p₀]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hp₀_norm : ‖p₀‖ = r_mid := by
    dsimp only [p₀]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr_mid_pos.le]
  have hp₀_V : p₀ ∈ V_sec := by
    refine ⟨by rw [hp₀_norm]; dsimp only [r_mid]; linarith,
      by rw [hp₀_norm]; have : r_mid < R₂ := hr_mid_hi.trans_le hrER₂
         nlinarith only [this, hw_ext_ge2, hR₂_pos],
      by rw [hp₀_rot, ofReal_re]; exact hr_mid_pos,
      by rw [hp₀_rot, Complex.arg_ofReal_of_nonneg hr_mid_pos.le, abs_zero]; positivity⟩
  have hp₀_log : cm1SectorLog θ₀ p₀ = (Real.log r_mid : ℂ) + (θ₀ : ℂ) * I := by
    apply Complex.ext
    · rw [cm1SectorLog_re, hp₀_norm]; simp
    · rw [cm1SectorLog_im, hp₀_rot, Complex.arg_ofReal_of_nonneg hr_mid_pos.le, add_zero]; simp
  have hw₀_R : (Real.log r_mid : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion r₂ r_E α m₀ := by
    have hkMmR : (k_M : ℝ) + (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hkMm
    have hkM0 : (0 : ℝ) ≤ (k_M : ℝ) := Nat.cast_nonneg k_M
    refine ⟨by simp [Real.log_lt_log hr₂ hr2_lt_mid],
      by simp [Real.log_lt_log hr_mid_pos hr_mid_hi],
      by simp; dsimp only [α_M] at hθ₀_lo; nlinarith only [Real.pi_pos, hθ₀_lo, hkM0],
      by simp; dsimp only [α_M] at hθ₀_hi; nlinarith only [Real.pi_pos, hθ₀_hi, hkMmR]⟩
  have hw₀_step : (Real.log r_mid : ℂ) + (θ₀ : ℂ) * I + logarithmicGraphStep ∈
      almostFlatLogRegion r₂ r_E α m₀ := by
    have hkMmR : (k_M : ℝ) + (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hkMm
    have hkM0 : (0 : ℝ) ≤ (k_M : ℝ) := Nat.cast_nonneg k_M
    refine ⟨by simp [logarithmicGraphStep, Real.log_lt_log hr₂ hr2_lt_mid],
      by simp [logarithmicGraphStep, Real.log_lt_log hr_mid_pos hr_mid_hi],
      by simp [logarithmicGraphStep]; dsimp only [α_M] at hθ₀_lo; nlinarith only [Real.pi_pos, hθ₀_lo, hkM0],
      by simp [logarithmicGraphStep]; dsimp only [α_M] at hθ₀_hi; nlinarith only [Real.pi_pos, hθ₀_hi, hkMmR]⟩
  have hw₀_M1 : (Real.log r_mid : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α_M m := by
    refine ⟨by simp [Real.log_lt_log hr₂ hr2_lt_mid],
      by simp [Real.log_lt_log hr_mid_pos (hr_mid_hi.trans_le hrER₂)],
      by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
  have hw₀_M2 : (Real.log r_mid : ℂ) + (θ₀ : ℂ) * I + logarithmicGraphStep ∈
      almostFlatLogRegion r₂ R₂ α_M m := by
    refine ⟨by simp [logarithmicGraphStep, Real.log_lt_log hr₂ hr2_lt_mid],
      by simp [logarithmicGraphStep, Real.log_lt_log hr_mid_pos (hr_mid_hi.trans_le hrER₂)],
      by simp [logarithmicGraphStep]; linarith [Real.pi_pos],
      by simp [logarithmicGraphStep]; linarith [Real.pi_pos]⟩
  obtain ⟨q₀, hq₀_proj, hq₀_lo, hq₀_hi⟩ := hpres_g _ hw₀_R hw₀_step
  have hord₀ : v₁ p₀ < v₂ p₀ := by
    dsimp only [v₁, v₂]; rw [hp₀_log, (hagree_M _ hw₀_M1).2, (hagree_M _ hw₀_M2).2]
    exact hq₀_lo.trans hq₀_hi
  have hpres₀ : TrappedPresence ctx.Y U_sec v₁ v₂ p₀ (‖p₀‖ / 64) := by
    have hp₀_U : p₀ ∈ U_sec := hscale.margin p₀ hp₀_V (mem_closedBall_self (by positivity))
    have hexp_p₀ : Complex.exp ((Real.log r_mid : ℂ) + (θ₀ : ℂ) * I) = p₀ := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_mid_pos]
    have hq_p₀ : spatialGraphProjection 0 1 (ctx.Y q₀) = p₀ := hq₀_proj.trans hexp_p₀
    have hv1_lt : v₁ p₀ < ctx.Y q₀ 2 := by
      dsimp only [v₁]; rw [hp₀_log, (hagree_M _ hw₀_M1).2]; exact hq₀_lo
    have hv2_gt : ctx.Y q₀ 2 < v₂ p₀ := by
      dsimp only [v₂]; rw [hp₀_log, (hagree_M _ hw₀_M2).2]; exact hq₀_hi
    have hthin0 := hscale.thin p₀ hp₀_V
    have hpos0 := hscale.positive p₀ hp₀_V
    refine ⟨q₀, ⟨by rw [hq_p₀]; exact hp₀_U, by rw [hq_p₀]; exact hv1_lt,
      by rw [hq_p₀]; exact hv2_gt⟩, ?_⟩
    have hle := physical_norm_le_radius_add_height (ctx.Y q₀ - wallMidpoint v₁ v₂ p₀)
    have hrad0 : catenoidSpatialRadius (ctx.Y q₀ - wallMidpoint v₁ v₂ p₀) = 0 := by
      change ‖spatialGraphProjection 0 1 (ctx.Y q₀ - wallMidpoint v₁ v₂ p₀)‖ = 0
      rw [map_sub, hq_p₀, spatialGraphProjection_wallMidpoint, sub_self, norm_zero]
    have hht0 : |(ctx.Y q₀ - wallMidpoint v₁ v₂ p₀) 2| < (v₂ p₀ - v₁ p₀) / 2 := by
      change |ctx.Y q₀ 2 - (v₁ p₀ + v₂ p₀) / 2| < (v₂ p₀ - v₁ p₀) / 2
      rw [abs_lt]; constructor <;> linarith
    have hgap0 : v₂ p₀ - v₁ p₀ ≤ (‖p₀‖ / 64) / 100 := (abs_le.mp hthin0).2
    linarith only [hle, hrad0, hht0, hgap0, hpos0]
  have hrad_range := spacer_corII37_radial_range hr_E_pos hR₂_pos (by linarith) hΩ₀R₂
  have hray_log (t : ℝ) :
      cm1SectorLog θ₀ (Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I)) = (t : ℂ) + (θ₀ : ℂ) * I := by
    have hnorm : ‖Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I)‖ = Real.exp t := by
      rw [Complex.norm_exp]; simp
    have hrot : Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I) * Complex.exp (-((θ₀ : ℂ) * I)) =
        ((Real.exp t : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; ring
    apply Complex.ext
    · rw [cm1SectorLog_re, hnorm, Real.log_exp]; simp
    · rw [cm1SectorLog_im, hrot, Complex.arg_ofReal_of_nonneg (Real.exp_pos t).le, add_zero]; simp
  have hray_ball_V : ∀ t ∈ Icc (Real.log R₂ - N_eff) (Real.log R₂ + N_eff),
      closedBall (Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I))
        ((1 / 25 : ℝ) * ‖Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I)‖) ⊆ V_sec := by
    intro t ht
    have hnorm : ‖Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I)‖ = Real.exp t := by
      rw [Complex.norm_exp]; simp
    have hrot : Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I) * Complex.exp (-((θ₀ : ℂ) * I)) =
        ((Real.exp t : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; ring
    have hexp_lo : Real.exp (-N_eff) * R₂ ≤ Real.exp t := by
      calc Real.exp (-N_eff) * R₂ = Real.exp (Real.log R₂ - N_eff) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hR₂_pos, mul_comm]
        _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
    have hexp_hi : Real.exp t ≤ Real.exp N_eff * R₂ := by
      calc Real.exp t ≤ Real.exp (Real.log R₂ + N_eff) := Real.exp_le_exp.mpr ht.2
        _ = Real.exp N_eff * R₂ := by rw [Real.exp_add, Real.exp_log hR₂_pos, mul_comm]
    have hmem : Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I) ∈
        cm1PolarSector (((8 / 7 : ℝ) * r₂) / (1 - 1 / 25))
          (((8 / 9 : ℝ) * (w_ext * R₂)) / (1 + 1 / 25)) θ₀ (Real.pi / 8) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hnorm]
        have h1 : ((8 / 7 : ℝ) * r₂) / (1 - (1 / 25 : ℝ)) < (8 / 7 : ℝ) * r_E := by
          have hc : (1 - (1 / 25 : ℝ)) = 24 / 25 := by norm_num
          rw [hc]; linarith only [h2r₂, hr₂]
        linarith only [h1, hrad_range.1, hexp_lo]
      · rw [hnorm]
        have h1 : Real.exp N_eff * R₂ < ((8 / 9 : ℝ) * (w_ext * R₂)) / (1 + (1 / 25 : ℝ)) := by
          dsimp only [w_ext]
          have hc : (1 + (1 / 25 : ℝ)) = 26 / 25 := by norm_num
          rw [hc]
          have hp : 0 < Real.exp N_eff * R₂ := by positivity
          linarith only [hp]
        linarith only [hexp_hi, h1]
      · rw [hrot, ofReal_re]; exact Real.exp_pos t
      · rw [hrot, Complex.arg_ofReal_of_nonneg (Real.exp_pos t).le, abs_zero]; positivity
    exact cm1PolarSector_closedBall_subset (by norm_num) (by norm_num)
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_pos]) hmem
  have hV_sub_U : V_sec ⊆ U_sec := fun x hx =>
    hscale.margin x hx (mem_closedBall_self (by positivity))
  have hanchor_v : v₂ (Complex.exp ((Real.log R₂ : ℂ) + (θ₀ : ℂ) * I)) -
      v₁ (Complex.exp ((Real.log R₂ : ℂ) + (θ₀ : ℂ) * I)) ≤
      spacerCorII37Delta0 δ δ_p N_eff * R₂ := by
    dsimp only [v₁, v₂]; rw [hray_log (Real.log R₂)]
    exact hanchor_R₂ θ₀ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  obtain ⟨hr1, hharnack, hδp_bd⟩ := spacer_corII37_consecutive_sheets_order_and_harnack
    hwalls hscale hconn hp₀_V hord₀ hpres₀
    (fun z hz => (hsm z hz).1.of_le (by norm_num))
    (fun z hz => (hsm z hz).2.of_le (by norm_num))
    (fun z hz => (hmin z hz).1) (fun z hz => (hmin z hz).2)
    (fun z hz => (hgrad z hz).1) (fun z hz => (hgrad z hz).2)
    hR₂_pos hNeff0
    (fun t ht => (hray_ball_V t ht).trans hV_sub_U)
    (fun t ht => ball_subset_closedBall.trans (hray_ball_V t ht))
    hanchor_v
  refine ⟨?_, ?_⟩
  · intro t ht
    let z : ℂ := Complex.exp ((t : ℂ) + (θ₀ : ℂ) * I)
    have hz_norm : ‖z‖ = Real.exp t := by dsimp only [z]; rw [Complex.norm_exp]; simp
    have hz_rot : z * Complex.exp (-((θ₀ : ℂ) * I)) = ((Real.exp t : ℝ) : ℂ) := by
      dsimp only [z]; rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; ring
    have hz_V : z ∈ V_sec := by
      have hr_hi_pos : 0 < (8 / 9 : ℝ) * (w_ext * R₂) := by positivity
      refine ⟨by rw [hz_norm]; exact (Real.exp_log (by positivity : 0 < (8 / 7 : ℝ) * r₂)).symm ▸
          Real.exp_lt_exp.mpr ht.1,
        by rw [hz_norm]
           have h2 : t < Real.log ((8 / 9 : ℝ) * (w_ext * R₂)) := by
             simpa only [mul_assoc] using ht.2
           exact (Real.exp_log hr_hi_pos).symm ▸ Real.exp_lt_exp.mpr h2,
        by rw [hz_rot, ofReal_re]; exact Real.exp_pos t,
        by rw [hz_rot, Complex.arg_ofReal_of_nonneg (Real.exp_pos t).le, abs_zero]; positivity⟩
    have hord_z := (hr1 z hz_V).1
    dsimp only [v₁, v₂] at hord_z
    rwa [hray_log t] at hord_z
  · intro t ht
    have h1 := (hharnack t ht).1
    have h2 := hδp_bd (le_rfl : spacerCorII37Delta0 δ δ_p N_eff ≤ spacerCorII37Delta0 δ δ_p N_eff) t ht
    dsimp only [v₁, v₂] at h1 h2
    rw [hray_log t] at h1 h2
    exact ⟨h1, h2⟩

/-- **Node H6 Master Theorem (Corollary II.3.7-R1 on an immersed F6 spacer disk)**:
Given `CM1CorII31Step` and `0 < ε ≤ 10⁻⁶`, produces `(N_g > 10, Ω₁ > 12, Ω₀, m₀, k_M, m, δ₀)`
such that any strictly increasing `m₀`-valued horizontal `AlmostFlatMultigraph` `(Ψ_g, u_g)`
satisfying the Corollary II.3.1-R1 hypotheses with top-bottom separation `≤ δ₀ * R₂` near `R₂`
extends on its middle `m = ⌈N_g⌉₊ + 10` sheets to `(Ψ_M, u_M)` over `(r₂, 2 * exp (N_g + 1) * R₂)`
satisfying ALL Corollary II.3.7-R1 conclusions:
1. `AlmostFlatMultigraph` with slope `≤ spacerKappaPrime` and curvature `√2 κ r ≤ ε` on
   `((9 / 10) * R₂, 2 * exp (N_g + 1) * R₂)`;
2. strict sheet ordering `u_M w < u_M (w + 2πi)`, global injectivity `InjOn Ψ_M`, and
   `TrappedPresence` on the inner `(m - 2)` turns over `((8 / 7) * r₂, (8 / 9) * ω * R₂)`;
3. radial Harnack gap `0 < u_M (log t + i θ + 2πi) - u_M (log t + i θ) ≤ δ_p * R₂ / 1.0001`
   on `t ∈ [exp (-(N_g + 1)) * R₂, exp (N_g + 1) * R₂]`;
4. **unconditional CM I `(II.2.14)` at `α = 1/2`** on the fixed middle sheet `k_mid := k_M + m / 2`:
   for all `θ ∈ [α + 2π k_mid, α + 2π (k_mid + 1)]` and `s ∈ [R₂, 2 * R₂]`,
   `u_M (log s + i θ + 2πi) - u_M (log s + i θ) ≤ √(s / R₂) * (u_M (log R₂ + i θ + 2πi) - u_M (log R₂ + i θ))`. -/
theorem cm1_spacer_corII37
    (hII31 : CM1CorII31Step) {ε δ_p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 6) (hδp : 0 < δ_p) :
    ∃ (N_g Ω₁ Ω₀ δ₀ : ℝ) (m₀ k_M m : ℕ),
      10 < N_g ∧ 12 < Ω₁ ∧ Ω₀ = spacerCorII37Omega0 Ω₁ (N_g + 1) ∧
      0 < δ₀ ∧
      m = ⌈N_g⌉₊ + 10 ∧ k_M + m ≤ m₀ ∧ 1 ≤ k_M ∧ m + 2 ≤ m₀ ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        (ctx : CM1SpacerDiskContext M)
        {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
        {r₂ r_E R₂ α τ₁ : ℝ},
        0 < r₂ → 2 * r₂ ≤ r_E → r_E ≤ R₂ →
        Ω₀ * r_E < R₂ → 4 * Ω₁ * (2 * Real.exp (N_g + 1)) * R₂ < ctx.Rf →
        ctx.a_slab < r_E / 2 →
        0 ≤ τ₁ → τ₁ ≤ 1 / 10 ^ 6 →
        AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
          (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
          (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁ →
        (∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
          w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
          u_g w < u_g (w + logarithmicGraphStep)) →
        (∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
          |u_g w| ≤ r₂ / 2 + τ₁ * Real.exp w.re) →
        (∀ (t θ : ℝ), r₂ < t → t < R₂ → α < θ → θ < α + 2 * Real.pi →
          u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
            u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ (1 / 6400 : ℝ) * t) →
        (∀ θ : ℝ, α < θ → θ < α + 2 * Real.pi →
          ∀ t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂,
            u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
              u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ δ₀ * R₂) →
        CM1SpacerVerticalPresence ctx u_g r₂ r_E α m₀ →
        (∃ w_η ∈ almostFlatLogRegion r₂ r_E α m₀,
          CM1SpacerEscape ctx r_E (Ψ_g w_η : ℂ)) →
        let w_ext := 2 * Real.exp (N_g + 1)
        let α_M := α + 2 * Real.pi * (k_M : ℝ)
        let k_mid := k_M + m / 2
        ∃ (Ψ_M : ℂ → barrierRegularLocus ctx.Q) (u_M : ℂ → ℝ),
          AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
            (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ (w_ext * R₂) α_M m spacerKappaPrime ∧
          (∀ w ∈ almostFlatLogRegion r₂ R₂ α_M m, Ψ_M w = Ψ_g w ∧ u_M w = u_g w) ∧
          (∀ w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) α_M m,
            Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_M w) *
              Real.exp w.re ≤ ε) ∧
          (∀ w ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
              (α_M + 2 * Real.pi) (m - 2),
            w + logarithmicGraphStep ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
              (α_M + 2 * Real.pi) (m - 2) →
            u_M w < u_M (w + logarithmicGraphStep)) ∧
          InjOn Ψ_M (almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
              (α_M + 2 * Real.pi) (m - 2)) ∧
          (∀ w ∈ almostFlatLogRegion (Real.exp (-(N_g + 1)) * R₂) (Real.exp (N_g + 1) * R₂)
              (α_M + 2 * Real.pi) (m - 2),
            w + logarithmicGraphStep ∈ almostFlatLogRegion (Real.exp (-(N_g + 1)) * R₂)
              (Real.exp (N_g + 1) * R₂) (α_M + 2 * Real.pi) (m - 2) →
            0 < u_M (w + logarithmicGraphStep) - u_M w ∧
            u_M (w + logarithmicGraphStep) - u_M w ≤ δ_p * R₂ / (10001 / 10000 : ℝ)) ∧
          (∀ θ : ℝ, α + 2 * Real.pi * (k_mid : ℝ) ≤ θ → θ ≤ α + 2 * Real.pi * ((k_mid + 1 : ℕ) : ℝ) →
            ∀ s : ℝ, R₂ ≤ s → s ≤ 2 * R₂ →
              u_M ((Real.log s : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
                u_M ((Real.log s : ℂ) + (θ : ℂ) * I) ≤
                Real.sqrt (s / R₂) *
                  (u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
                    u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I))) := by
  obtain ⟨N_g, hNg10, hgrowth⟩ := spacer_corII37_sublinear_growth_half
  set N_eff : ℝ := N_g + 1
  set w_ext : ℝ := 2 * Real.exp N_eff
  set m : ℕ := ⌈N_g⌉₊ + 10
  have hω8 : 8 < w_ext := by
    have h1 : (4 : ℝ) < Real.exp N_eff := by
      have h2 := Real.add_one_lt_exp (by linarith : N_eff ≠ 0)
      linarith
    dsimp only [w_ext]; linarith
  obtain ⟨Ω₁, δ, m₀, k_M, hΩ₁12, hδ_pos, hδ_le, hkMm, hkM1, hm2, h31⟩ :=
    hII31 hω8 (by omega : 1 ≤ m) hε hε1
  set Ω₀ : ℝ := spacerCorII37Omega0 Ω₁ N_eff
  set δ₀ : ℝ := spacerCorII37Delta0 δ δ_p N_eff
  have hδ₀_pos : 0 < δ₀ := spacerCorII37Delta0_pos hδ_pos hδp
  have hδ₀_lt_δ : δ₀ < δ := spacerCorII37Delta0_lt_delta hδ_pos
  refine ⟨N_g, Ω₁, Ω₀, δ₀, m₀, k_M, m, hNg10, hΩ₁12, rfl, hδ₀_pos, rfl, hkMm, hkM1, hm2, ?_⟩
  intro M _ _ _ ctx Ψ_g u_g r₂ r_E R₂ α τ₁ hr₂ h2r₂ hrER₂ hΩ₀R₂ hRf ha_slab hτ₁0 hτ₁1
    hmg_g hord_g hht_g hthin_g hgap_g hpres_g hη_g
  have hΩ₁_pos : 0 < Ω₁ := by linarith
  have hr_E_pos : 0 < r_E := by linarith
  have hR₂_pos : 0 < R₂ := by linarith
  have hexp_ge1 : 1 ≤ Real.exp N_eff := Real.one_le_exp (by linarith)
  have h4Ω₁rE : 4 * Ω₁ * r_E < R₂ := by
    have hle : 4 * Ω₁ * r_E ≤ Ω₀ * r_E := by
      dsimp only [Ω₀]; unfold spacerCorII37Omega0
      have h1 : 0 < 4 * Ω₁ * r_E := by positivity
      nlinarith only [hexp_ge1, h1]
    linarith only [hle, hΩ₀R₂]
  have hgap_δ : ∀ θ : ℝ, α < θ → θ < α + 2 * Real.pi →
      ∀ t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂,
        u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
          u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ δ * R₂ := fun θ h1 h2 t ht =>
    (hgap_g θ h1 h2 t ht).trans (mul_le_mul_of_nonneg_right hδ₀_lt_δ.le hR₂_pos.le)
  -- Step 1: Invoke Node H5 (`CM1CorII31Step`).
  obtain ⟨Ψ_M, u_M, hmg_M, hagree_M, hgap_M, hht_M, hcurv_M⟩ :=
    h31 ctx hr₂ h2r₂ hrER₂ h4Ω₁rE hRf ha_slab hτ₁0 hτ₁1 hmg_g hord_g hht_g hthin_g
      hgap_δ hpres_g hη_g
  set α_M : ℝ := α + 2 * Real.pi * (k_M : ℝ)
  set k_mid : ℕ := k_M + m / 2
  have hRf_2ω : 2 * (w_ext * R₂) < ctx.Rf := by
    have h1 : 2 * (w_ext * R₂) < 4 * Ω₁ * w_ext * R₂ := by
      have hωR : 0 < w_ext * R₂ := mul_pos (by positivity) hR₂_pos
      nlinarith only [hΩ₁12, hωR]
    dsimp only [w_ext, N_eff] at h1
    exact h1.trans hRf
  have hanchor_R₂ := cm1_spacer_corII37_anchor_gap ctx hr₂ h2r₂ hrER₂ hΩ₁12 h4Ω₁rE hω8 hkMm
    hord_g hgap_g hmg_M hagree_M
  have hsector_all : ∀ θ₀ : ℝ, α_M + Real.pi / 3 ≤ θ₀ →
      θ₀ + 2 * Real.pi + Real.pi / 3 ≤ α_M + 2 * Real.pi * (m : ℝ) →
      (∀ t ∈ Ioo (Real.log ((8 / 7 : ℝ) * r₂)) (Real.log ((8 / 9 : ℝ) * w_ext * R₂)),
        u_M ((t : ℂ) + (θ₀ : ℂ) * I) < u_M ((t : ℂ) + (θ₀ : ℂ) * I + logarithmicGraphStep)) ∧
      (∀ t ∈ Icc (Real.log R₂ - N_eff) (Real.log R₂ + N_eff),
        0 < u_M ((t : ℂ) + (θ₀ : ℂ) * I + logarithmicGraphStep) - u_M ((t : ℂ) + (θ₀ : ℂ) * I) ∧
        u_M ((t : ℂ) + (θ₀ : ℂ) * I + logarithmicGraphStep) - u_M ((t : ℂ) + (θ₀ : ℂ) * I) ≤
          δ_p * R₂ / (10001 / 10000 : ℝ)) := fun θ₀ hlo hhi =>
    cm1_spacer_corII37_sector_order ctx hr₂ h2r₂ hrER₂ hΩ₁12 (by dsimp only [N_eff]; linarith only [hNg10])
      hΩ₀R₂ hRf_2ω hkMm hmg_M hagree_M hgap_M hht_M hpres_g hanchor_R₂ hlo hhi
  -- Step 3: Strict ordering and global injectivity on the inner `(m - 2)` turns!
  have hstep_im : logarithmicGraphStep.im = 2 * Real.pi := by simp [logarithmicGraphStep]
  have hord_inner : ∀ w ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
      (α_M + 2 * Real.pi) (m - 2),
      w + logarithmicGraphStep ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
        (α_M + 2 * Real.pi) (m - 2) →
      u_M w < u_M (w + logarithmicGraphStep) := by
    intro w hw hw'
    have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      have : 2 ≤ m := by omega
      exact Nat.cast_sub this
    have hlo : α_M + Real.pi / 3 ≤ w.im := by linarith only [hw.2.2.1, Real.pi_pos]
    have hhi : w.im + 2 * Real.pi + Real.pi / 3 ≤ α_M + 2 * Real.pi * (m : ℝ) := by
      have h2 := hw'.2.2.2
      rw [add_im, hstep_im, hm_sub, mul_sub] at h2
      linarith only [h2, Real.pi_pos]
    have hweq : (w.re : ℂ) + (w.im : ℂ) * I = w := by apply Complex.ext <;> simp
    have hres := (hsector_all w.im hlo hhi).1 w.re ⟨hw.1, hw.2.1⟩
    rwa [hweq] at hres
  have hmg_inner : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M
      ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2) spacerKappaPrime := by
    have hsub : almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
        (α_M + 2 * Real.pi) (m - 2) ⊆ almostFlatLogRegion r₂ (w_ext * R₂) α_M m := by
      intro w hw
      have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
      refine ⟨(Real.log_lt_log hr₂ (by linarith)).trans hw.1,
        hw.2.1.trans (Real.log_lt_log (by positivity) (by nlinarith only [hω8, hR₂_pos])),
        by linarith only [hw.2.2.1, Real.pi_pos],
        by have h2 := hw.2.2.2; rw [hm_sub, mul_sub] at h2; linarith only [h2, Real.pi_pos]⟩
    exact
      { orthogonal := hmg_M.orthogonal
        continuous := hmg_M.continuous.mono hsub
        graph := fun w hw => hmg_M.graph w (hsub hw)
        smooth := fun w hw => hmg_M.smooth w (hsub hw)
        minimal := fun w hw => hmg_M.minimal w (hsub hw)
        gradient := fun w hw => hmg_M.gradient w (hsub hw)
        curvature := fun w hw => hmg_M.curvature w (hsub hw) }
  have hinj_inner : InjOn Ψ_M (almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
      (α_M + 2 * Real.pi) (m - 2)) :=
    (cm1_multigraph_injOn_of_strict_sheet_order hmg_inner (Or.inl hord_inner)).2
  -- Step 4: Radial Harnack bound on `[exp (-N_eff) * R₂, exp N_eff * R₂]`.
  have hharnack_inner : ∀ w ∈ almostFlatLogRegion (Real.exp (-N_eff) * R₂) (Real.exp N_eff * R₂)
      (α_M + 2 * Real.pi) (m - 2),
      w + logarithmicGraphStep ∈ almostFlatLogRegion (Real.exp (-N_eff) * R₂) (Real.exp N_eff * R₂)
        (α_M + 2 * Real.pi) (m - 2) →
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧
      u_M (w + logarithmicGraphStep) - u_M w ≤ δ_p * R₂ / (10001 / 10000 : ℝ) := by
    intro w hw hw'
    have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
    have hlo : α_M + Real.pi / 3 ≤ w.im := by linarith only [hw.2.2.1, Real.pi_pos]
    have hhi : w.im + 2 * Real.pi + Real.pi / 3 ≤ α_M + 2 * Real.pi * (m : ℝ) := by
      have h2 := hw'.2.2.2
      rw [add_im, hstep_im, hm_sub, mul_sub] at h2
      linarith only [h2, Real.pi_pos]
    have ht1 : Real.log R₂ - N_eff ≤ w.re := by
      have h1 := hw.1
      rw [Real.log_mul (Real.exp_pos _).ne' hR₂_pos.ne', Real.log_exp] at h1
      linarith only [h1]
    have ht2 : w.re ≤ Real.log R₂ + N_eff := by
      have h2 := hw.2.1
      rw [Real.log_mul (Real.exp_pos _).ne' hR₂_pos.ne', Real.log_exp] at h2
      linarith only [h2]
    have hweq : (w.re : ℂ) + (w.im : ℂ) * I = w := by apply Complex.ext <;> simp
    have hres := (hsector_all w.im hlo hhi).2 w.re ⟨ht1, ht2⟩
    rwa [hweq] at hres
  -- Step 5: Unconditional CM I `(II.2.14)` at `α = 1/2` on the fixed middle sheet `k_mid`!
  have hsublin : ∀ θ : ℝ, α + 2 * Real.pi * (k_mid : ℝ) ≤ θ →
      θ ≤ α + 2 * Real.pi * ((k_mid + 1 : ℕ) : ℝ) →
      ∀ s : ℝ, R₂ ≤ s → s ≤ 2 * R₂ →
        u_M ((Real.log s : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
          u_M ((Real.log s : ℂ) + (θ : ℂ) * I) ≤
          Real.sqrt (s / R₂) *
            (u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
              u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I)) := by
    set θ_base : ℝ := α + 2 * Real.pi * (k_mid : ℝ)
    let u_c : ℂ → ℝ := fun z => u_M (z + (θ_base : ℂ) * I)
    have hmg_sublin := hmg_M.sublinearSep spacerKappaPrime_pos.le
      (spacerKappaPrime_le_r1.trans (by norm_num))
    have hre_sh (z : ℂ) : (z + (θ_base : ℂ) * I).re = z.re := by simp
    have him_sh (z : ℂ) : (z + (θ_base : ℂ) * I).im = z.im + θ_base := by simp
    have hmaps_graph : MapsTo (fun z : ℂ => z + (θ_base : ℂ) * I)
        (sublinearSepGraphRegion R₂ N_g) (almostFlatLogRegion r₂ (w_ext * R₂) α_M m) := by
      intro z hz
      obtain ⟨hre1, hre2⟩ := abs_lt.mp hz.1
      obtain ⟨him1, him2⟩ := abs_lt.mp hz.2
      have hrad := spacer_corII37_radial_range hr_E_pos hR₂_pos (by linarith) hΩ₀R₂
      have hr2_lt : r₂ < Real.exp (-N_eff) * R₂ := by linarith [hrad.1, h2r₂, hr₂]
      have hhi_lt : Real.exp N_eff * R₂ < w_ext * R₂ := by
        dsimp only [w_ext]; nlinarith only [Real.exp_pos N_eff, hR₂_pos]
      have hceil : N_g ≤ (⌈N_g⌉₊ : ℝ) := Nat.le_ceil N_g
      have hdiv_lo : (⌈N_g⌉₊ : ℝ) / 2 + 4 ≤ ((m / 2 : ℕ) : ℝ) := by
        have : ⌈N_g⌉₊ + 8 ≤ 2 * (m / 2) := by omega
        have hcast : (⌈N_g⌉₊ : ℝ) + 8 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_hi : ((m / 2 : ℕ) : ℝ) + (⌈N_g⌉₊ : ℝ) / 2 + 4 ≤ (m : ℝ) := by
        have : 2 * (m / 2) + ⌈N_g⌉₊ + 8 ≤ 2 * m := by omega
        have hcast : 2 * ((m / 2 : ℕ) : ℝ) + (⌈N_g⌉₊ : ℝ) + 8 ≤ 2 * (m : ℝ) := by exact_mod_cast this
        linarith
      have hθbase_eq : θ_base = α_M + 2 * Real.pi * ((m / 2 : ℕ) : ℝ) := by
        dsimp only [θ_base, α_M, k_mid]; push_cast; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre_sh]
        have h1 : Real.log r₂ < Real.log (Real.exp (-N_eff) * R₂) := Real.log_lt_log hr₂ hr2_lt
        rw [Real.log_mul (Real.exp_pos _).ne' hR₂_pos.ne', Real.log_exp] at h1
        dsimp only [N_eff] at h1; linarith only [h1, hre1]
      · rw [hre_sh]
        have h2 : Real.log (Real.exp N_eff * R₂) < Real.log (w_ext * R₂) :=
          Real.log_lt_log (by positivity) hhi_lt
        rw [Real.log_mul (Real.exp_pos _).ne' hR₂_pos.ne', Real.log_exp] at h2
        dsimp only [N_eff] at h2; linarith only [h2, hre2]
      · rw [him_sh, hθbase_eq]
        nlinarith only [Real.pi_gt_three, hceil, hdiv_lo, him1]
      · rw [him_sh, hθbase_eq]
        nlinarith only [Real.pi_gt_three, hceil, hdiv_hi, him2]
    have huc_graph : SublinearSepMinimalGraph u_c (sublinearSepGraphRegion R₂ N_g) :=
      cm1_sublinearSepMinimalGraph_shift_im hmg_sublin hmaps_graph
    have huc_pos : ∀ z ∈ sublinearSepSheetRegion R₂ N_g, 0 < sublinearSepSeparation u_c z := by
      intro z hz
      obtain ⟨hre1, hre2⟩ := abs_lt.mp hz.1
      obtain ⟨him1, him2⟩ := abs_lt.mp hz.2
      have hceil : N_g ≤ (⌈N_g⌉₊ : ℝ) := Nat.le_ceil N_g
      have hdiv_lo : (⌈N_g⌉₊ : ℝ) / 2 + 4 ≤ ((m / 2 : ℕ) : ℝ) := by
        have : ⌈N_g⌉₊ + 8 ≤ 2 * (m / 2) := by omega
        have hcast : (⌈N_g⌉₊ : ℝ) + 8 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_hi : ((m / 2 : ℕ) : ℝ) + (⌈N_g⌉₊ : ℝ) / 2 + 4 ≤ (m : ℝ) := by
        have : 2 * (m / 2) + ⌈N_g⌉₊ + 8 ≤ 2 * m := by omega
        have hcast : 2 * ((m / 2 : ℕ) : ℝ) + (⌈N_g⌉₊ : ℝ) + 8 ≤ 2 * (m : ℝ) := by exact_mod_cast this
        linarith
      have hθbase_eq : θ_base = α_M + 2 * Real.pi * ((m / 2 : ℕ) : ℝ) := by
        dsimp only [θ_base, α_M, k_mid]; push_cast; ring
      have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
      have hw1 : z + (θ_base : ℂ) * I ∈
          almostFlatLogRegion (Real.exp (-N_eff) * R₂) (Real.exp N_eff * R₂)
            (α_M + 2 * Real.pi) (m - 2) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hre_sh, Real.log_mul (Real.exp_pos _).ne' hR₂_pos.ne', Real.log_exp]
          dsimp only [N_eff]; linarith only [hre1]
        · rw [hre_sh, Real.log_mul (Real.exp_pos _).ne' hR₂_pos.ne', Real.log_exp]
          dsimp only [N_eff]; linarith only [hre2]
        · rw [him_sh, hθbase_eq]
          nlinarith only [Real.pi_gt_three, hceil, hdiv_lo, him1]
        · rw [him_sh, hθbase_eq, hm_sub, mul_sub]
          nlinarith only [Real.pi_gt_three, hceil, hdiv_hi, him2]
      have hw2 : z + (θ_base : ℂ) * I + logarithmicGraphStep ∈
          almostFlatLogRegion (Real.exp (-N_eff) * R₂) (Real.exp N_eff * R₂)
            (α_M + 2 * Real.pi) (m - 2) := by
        refine ⟨by simpa [logarithmicGraphStep] using hw1.1,
          by simpa [logarithmicGraphStep] using hw1.2.1,
          by rw [add_im, hstep_im, him_sh, hθbase_eq]
             nlinarith only [Real.pi_gt_three, hceil, hdiv_lo, him1],
          by rw [add_im, hstep_im, him_sh, hθbase_eq, hm_sub, mul_sub]
             nlinarith only [Real.pi_gt_three, hceil, hdiv_hi, him2]⟩
      have hpos := (hharnack_inner _ hw1 hw2).1
      unfold sublinearSepSeparation; dsimp only [u_c]
      rwa [show z + logarithmicGraphStep + (θ_base : ℂ) * I =
        z + (θ_base : ℂ) * I + logarithmicGraphStep by ring]
    intro θ hθ1 hθ2 s hs1 hs2
    set φ : ℝ := θ - θ_base
    have hφ1 : 0 ≤ φ := by dsimp only [φ, θ_base]; linarith
    have hφ2 : φ ≤ 2 * Real.pi := by
      dsimp only [φ, θ_base]; push_cast at hθ2; linarith
    have hg := hgrowth R₂ u_c hR₂_pos huc_graph huc_pos φ hφ1 hφ2 s hs1 hs2
    unfold sublinearSepSeparation at hg
    dsimp only [u_c] at hg
    have hrew (x : ℝ) : (Real.log x : ℂ) + (φ : ℂ) * I + (θ_base : ℂ) * I =
        (Real.log x : ℂ) + (θ : ℂ) * I := by
      dsimp only [φ]; push_cast; ring
    have hrew2 (x : ℝ) : (Real.log x : ℂ) + (φ : ℂ) * I + logarithmicGraphStep + (θ_base : ℂ) * I =
        (Real.log x : ℂ) + (θ : ℂ) * I + logarithmicGraphStep := by
      dsimp only [φ]; push_cast; ring
    simpa only [hrew, hrew2] using hg
  exact ⟨Ψ_M, u_M, hmg_M, hagree_M, hcurv_M, hord_inner, hinj_inner, hharnack_inner, hsublin⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_sector_trapped_walls
#print axioms TwoAxisHelicoid.cm1_spacer_corII37
