import TwoAxisHelicoid.PaperUniformSmoothNormalBand
import TwoAxisHelicoid.LoopOrientationCircle

/-! Genuine regular deformations preserve the original curve spin value.
All maps use the release representation of the punctured tangent bundle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper.CollarDeformation
open Set Filter Topology Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold Bundle
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
theorem fixedChart_surfaceCurveVelocity
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    {y₀ : Y} {t : ℝ} (ht : u (t : OrientationCircle) ∈ (chartAt ℂ y₀).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y₀
      (⟨u (t : OrientationCircle), surfaceCurveVelocity u t⟩ : TangentBundle 𝓘(ℂ) Y)).2 =
    deriv (fun r : ℝ => chartAt ℂ y₀ (u (r : OrientationCircle))) t := by
  let y := u (t : OrientationCircle)
  let c₀ := chartAt ℂ y₀
  let cy := chartAt ℂ y
  let g : ℂ → ℂ := c₀ ∘ cy.symm
  let f : ℝ → ℂ := fun r => cy (u (r : OrientationCircle))
  have hf_cd : ContDiffAt ℝ 1 f t := (contMDiffAt_iff_target.mp (smooth t)).2.contDiffAt
  have hf : HasDerivAt f (surfaceCurveVelocity u t) t :=
    (hf_cd.differentiableAt (by simp)).hasDerivAt
  have hg_cd : ContDiffAt ℂ ω g (f t) := chart_transition_holomorphic_at ht
  have hg_fd : HasFDerivAt g (fderiv ℂ g (f t)) (f t) :=
    (hg_cd.differentiableAt (by simp)).hasFDerivAt
  have hcomp_fd := (hg_fd.restrictScalars ℝ).comp t hf.hasFDerivAt
  have hcomp_d : HasDerivAt (g ∘ f) (fderiv ℂ g (f t) (surfaceCurveVelocity u t)) t := by
    convert hcomp_fd.hasDerivAt using 1
    simp
  have hev : (fun r : ℝ => c₀ (u (r : OrientationCircle))) =ᶠ[𝓝 t] (g ∘ f) := by
    have hsrc : ∀ᶠ r : ℝ in 𝓝 t, u (r : OrientationCircle) ∈ cy.source :=
      smooth.continuous.continuousAt (cy.open_source.mem_nhds (mem_chart_source ℂ y))
    filter_upwards [hsrc] with r hr
    change c₀ (u (r : OrientationCircle)) = c₀ (cy.symm (cy (u (r : OrientationCircle))))
    rw [cy.left_inv hr]
  have hd_eq : deriv (fun r : ℝ => c₀ (u (r : OrientationCircle))) t =
      fderiv ℂ g (f t) (surfaceCurveVelocity u t) :=
    (hcomp_d.congr_of_eventuallyEq hev).deriv
  rw [hd_eq]
  change (tangentBundleCore 𝓘(ℂ) Y).coordChange (achart ℂ y) (achart ℂ y₀) y
      (surfaceCurveVelocity u t) = fderiv ℂ g (f t) (surfaceCurveVelocity u t)
  simp [tangentBundleCore, g, f, c₀, cy, fderivWithin_univ]
  exact Or.inl rfl
end
private theorem path_loop_homology_congr {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x x) (q : Path y y) (same : ∀ t, p t = q t) :
    geometricLoopHomologyClass p = geometricLoopHomologyClass q := by
  have eq := p.source.symm.trans ((same 0).trans q.source)
  subst y
  exact congrArg geometricLoopHomologyClass (Path.ext (funext same))

section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Descend the true periodic tangent map to the parameter circle. -/
def regularCurveTangentCircle (u : C(OrientationCircle,Y))
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (reg : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) : C(OrientationCircle,SurfaceNonzeroTangent Y) :=
  (loop_as_orientation_circle (regularCurveTangentLoop u sm reg)).choose

theorem regularCurveTangentCircle_eval (u : C(OrientationCircle,Y))
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (reg : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) (t : unitInterval) :
    regularCurveTangentCircle u sm reg (t.1 : OrientationCircle) = regularCurveTangentLoop u sm reg t :=
  (loop_as_orientation_circle (regularCurveTangentLoop u sm reg)).choose_spec.1 t

theorem regularCurveTangentCircle_class (u : C(OrientationCircle,Y))
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (reg : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    geometricCircleHomologyClass (regularCurveTangentCircle u sm reg) =
      geometricLoopHomologyClass (regularCurveTangentLoop u sm reg) :=
  path_loop_homology_congr _ _ (regularCurveTangentCircle_eval u sm reg)

variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y)) (sq : IsSurfaceSpinSquare E μ)

/-- A free homotopy through nonzero tangents suffices for equality of the
original turning values. This includes isotopies with moving base points
and changing tangent directions. -/
theorem actual_spin_invariant_under_tangent_homotopy (u v : C(OrientationCircle,Y))
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => v (t : OrientationCircle)))
    (ru : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) (rv : ∀ t : ℝ, surfaceCurveVelocity v t ≠ 0)
    (hom : ContinuousMap.Homotopic (regularCurveTangentCircle u su ru) (regularCurveTangentCircle v sv rv)) :
    surfaceCurveSpinValue E μ sq u su ru = surfaceCurveSpinValue E μ sq v sv rv := by
  rw [surfaceCurveSpinValue_eq_tangent_character E μ sq,surfaceCurveSpinValue_eq_tangent_character E μ sq v]
  exact congrArg (fun x=>surfaceTangentSpinCharacter E μ sq x+1)
    ((regularCurveTangentCircle_class u su ru).symm.trans ((geometricCircleHomologyClass_of_free_homotopy hom).trans (regularCurveTangentCircle_class v sv rv)))

end
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinHomotopySlice (F : C(ℝ × OrientationCircle,Y)) (s : ℝ) : C(OrientationCircle,Y) :=
  ⟨fun t => F (s,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩

def smoothSpinFamily (F : C(ℝ × OrientationCircle,Y)) : Prop :=
  ContMDiff 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) 1 (fun p : ℝ × ℝ => F (p.1,(p.2 : OrientationCircle)))

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spinHomotopySlice_contMDiff (F : C(ℝ × OrientationCircle,Y)) (hf : smoothSpinFamily F) (s : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => spinHomotopySlice F s (t : OrientationCircle)) :=
  hf.comp ((show ContDiff ℝ 1 (fun t : ℝ => (s,t)) from contDiff_const.prodMk contDiff_id).contMDiff)

/-- Joint continuity of true velocity vectors in a regular homotopy,
derived from a single C¹ map in its two real parameters. -/
theorem spinFamily_velocity_continuous (F : C(ℝ × OrientationCircle,Y)) (hf : smoothSpinFamily F) :
    Continuous (fun p : ℝ × ℝ => (⟨F (p.1,(p.2 : OrientationCircle)),
      surfaceCurveVelocity (spinHomotopySlice F p.1) p.2⟩ : TangentBundle 𝓘(ℂ) Y)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let f : ℝ × ℝ → Y := fun r => F (r.1,(r.2 : OrientationCircle))
  let y := f p
  let c := chartAt ℂ y
  let g : ℝ × ℝ → ℂ := fun r => c (f r)
  have hs : ContDiffAt ℝ 1 g p := (contMDiffAt_iff_target.mp (hf p)).2.contDiffAt
  have hd : ContinuousAt (fun r => fderiv ℝ g r (0,1)) p :=
    ((ContinuousLinearMap.apply ℝ ℂ ((0,1):ℝ×ℝ)).continuous.continuousAt).comp
      (hs.fderiv_right (m:=0) (by simp)).continuousAt
  apply (FiberBundle.continuousAt_totalSpace ℂ _).mpr
  refine ⟨hf.continuous.continuousAt,hd.congr_of_eventuallyEq ?_⟩
  have inside : ∀ᶠ r in 𝓝 p, f r ∈ c.source :=
    hf.continuous.continuousAt (c.open_source.mem_nhds (mem_chart_source ℂ y))
  filter_upwards [inside,hs.eventually (by norm_num)] with r hr sr
  have curve := fixedChart_surfaceCurveVelocity (spinHomotopySlice F r.1) (spinHomotopySlice_contMDiff F hf r.1) hr
  have line : HasDerivAt (fun t : ℝ => (r.1,t)) (0,1) r.2 :=
    (hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id' r.2)
  have d := (sr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r.2 line
  exact curve.trans d.deriv

theorem regularCurveTangentCircle_eval_real (u : C(OrientationCircle,Y))
    (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (reg : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) (t : ℝ) :
    (regularCurveTangentCircle u sm reg (t : OrientationCircle)).1 =
      (⟨u (t : OrientationCircle),surfaceCurveVelocity u t⟩ : TangentBundle 𝓘(ℂ) Y) := by
  let P : ℝ → Prop := fun r => (regularCurveTangentCircle u sm reg (r : OrientationCircle)).1 =
    (⟨u (r : OrientationCircle),surfaceCurveVelocity u r⟩ : TangentBundle 𝓘(ℂ) Y)
  have per : Function.Periodic P 1 := by
    intro r
    have base : ((r+1 : ℝ) : OrientationCircle) = (r : OrientationCircle) := AddCircle.coe_add_period (1:ℝ) r
    have pair : (⟨u ((r+1:ℝ):OrientationCircle),surfaceCurveVelocity u (r+1)⟩ : TangentBundle 𝓘(ℂ) Y) =
        ⟨u (r:OrientationCircle),surfaceCurveVelocity u r⟩ :=
      Bundle.TotalSpace.ext (congrArg u base) (heq_of_eq (surfaceCurveVelocity_periodic u r))
    dsimp only [P]
    rw [pair,base]
  have eq := per.int_mul ⌊t⌋ (Int.fract t)
  rw [mul_one,Int.fract_add_floor] at eq
  change P t
  rw [eq]
  let s : unitInterval := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  exact congrArg Subtype.val (regularCurveTangentCircle_eval u sm reg s)

end
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A regular homotopy of genuine parametrized curves induces a free
homotopy of their true nonzero tangent lifts. The only regularity input
is joint C¹ regularity of the curves themselves. -/
theorem physical_regular_homotopy_lifts (F : C(ℝ × OrientationCircle,Y)) (hf : smoothSpinFamily F)
    (reg : ∀ (s : unitInterval) (t : ℝ), surfaceCurveVelocity (spinHomotopySlice F s.1) t ≠ 0) :
    ContinuousMap.Homotopic
      (regularCurveTangentCircle (spinHomotopySlice F (0:unitInterval).1) (spinHomotopySlice_contMDiff F hf _) (reg 0))
      (regularCurveTangentCircle (spinHomotopySlice F (1:unitInterval).1) (spinHomotopySlice_contMDiff F hf _) (reg 1)) := by
  let L : unitInterval × OrientationCircle → SurfaceNonzeroTangent Y := fun z =>
    regularCurveTangentCircle (spinHomotopySlice F z.1.1) (spinHomotopySlice_contMDiff F hf _) (reg z.1) z.2
  have openQ : IsOpenQuotientMap (fun t : ℝ => (t : OrientationCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  let q : unitInterval × ℝ → unitInterval × OrientationCircle := Prod.map id (fun t : ℝ => (t : OrientationCircle))
  have quot : IsQuotientMap q := (IsOpenQuotientMap.id.prodMap openQ).isQuotientMap
  have lc : Continuous L := by
    apply quot.continuous_iff.mpr
    apply continuous_induced_rng.mpr
    have h := (spinFamily_velocity_continuous F hf).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd :
        Continuous (fun z : unitInterval × ℝ => (z.1.1,z.2)))
    apply h.congr
    intro z
    exact (regularCurveTangentCircle_eval_real (spinHomotopySlice F z.1.1) (spinHomotopySlice_contMDiff F hf _)
      (reg z.1) z.2).symm
  exact ⟨{toFun := L,continuous_toFun := lc,map_zero_left := fun _ => rfl,map_one_left := fun _ => rfl}⟩

variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- The actual spin winding is invariant along regular homotopies on any
Riemann surface. The marked point and tangent are both allowed to move. -/
theorem surfaceCurveSpinValue_regular_homotopy (F : C(ℝ × OrientationCircle,Y)) (hf : smoothSpinFamily F)
    (reg : ∀ (s : unitInterval) (t : ℝ), surfaceCurveVelocity (spinHomotopySlice F s.1) t ≠ 0) :
    surfaceCurveSpinValue E μ sq (spinHomotopySlice F (0:unitInterval).1) (spinHomotopySlice_contMDiff F hf _) (reg 0) =
    surfaceCurveSpinValue E μ sq (spinHomotopySlice F (1:unitInterval).1) (spinHomotopySlice_contMDiff F hf _) (reg 1) :=
  actual_spin_invariant_under_tangent_homotopy E μ sq _ _ _ _ _ _ (physical_regular_homotopy_lifts F hf reg)

end
end TwoAxisHelicoid.Paper.CollarDeformation
#print axioms TwoAxisHelicoid.Paper.CollarDeformation.surfaceCurveSpinValue_regular_homotopy
