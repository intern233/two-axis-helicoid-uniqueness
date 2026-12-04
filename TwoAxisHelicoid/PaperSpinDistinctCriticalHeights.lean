import TwoAxisHelicoid.PaperSpinMorseGermTranslation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold Gradient SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Relative separation of the actual critical values on a compact region.
The critical points on this region stay at the same physical points, and
the zero level and its germ also stay fixed. -/
theorem spin_morse_distinct_critical_heights {K : Set Y} (ck : IsCompact K)
    (f : Y→ℝ) (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f) (m : ∀ y∈K,spinSurfaceMorseAt f y)
    (zr : ∀ y,f y=0 → spinSurfaceRegularAt f y) :
    ∃ g : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧ (∀ y,f y=0→g =ᶠ[𝓝 y] f) ∧
      (∀ y,g y=0 ↔ f y=0) ∧ (∀ y∈K,spinSurfaceRegularAt g y ↔ spinSurfaceRegularAt f y) ∧
      (∀ y∈K,spinSurfaceMorseAt g y) ∧ Set.InjOn g (K ∩ {y | ¬spinSurfaceRegularAt g y}) := by
  classical
  let C := K ∩ {y | ¬spinSurfaceRegularAt f y}
  have fin : C.Finite := spin_morse_critical_points_finite sf ck m
  let := fin.fintype
  have zn : 0∉f '' C := by rintro ⟨y,⟨_,bad⟩,eq⟩;exact bad (zr y eq)
  obtain ⟨r,rp,skip⟩ := Metric.mem_nhds_iff.mp ((fin.image f).isClosed.isOpen_compl.mem_nhds zn)
  let O := {y:Y | r/2 < |f y|}
  have inc (i:C) : (i:Y)∈O := by
    have lower : r≤|f i| := le_of_not_gt (fun lt=>skip (show f i∈ball (0:ℝ) r by simpa [Real.dist_eq] using lt) (mem_image_of_mem _ i.2))
    change r/2 < |f i|
    linarith
  let k (i:C) : ℝ := ((Fintype.equivFin C i).val:ℝ)
  have ik : Function.Injective k := by
    intro i j eq
    apply (Fintype.equivFin C).injective
    apply Fin.ext
    dsimp [k] at eq
    exact_mod_cast eq
  obtain ⟨h,sh,ch,sup,slope⟩ := spin_finite_marked_height_offset (fun i:C=>(i:Y)) Subtype.val_injective
    (isOpen_lt continuous_const sf.continuous.abs) inc k
  let G (p:ℝ) (y:Y) := f y+p*h y
  let N := ⋃ i:C,interior {y:Y | h y=k i}
  have on : IsOpen N := isOpen_iUnion (fun _=>isOpen_interior)
  have each (i:C) : (i:Y)∈N := mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (slope i)⟩
  have joint (a:Y) (p:ℝ) (z:ℂ) (hz:z∈(chartAt ℂ a).target) :
      ContDiffAt ℝ ∞ (fun w : ℝ × ℂ=>G w.1 ((chartAt ℂ a).symm w.2)) (p,z) := by
    let c:=chartAt ℂ a
    have ci := smoothSurfaceChartInverse_at a hz
    have fs : ContDiffAt ℝ ∞ (f ∘ c.symm) z := (sf.contMDiffAt.comp z ci).contDiffAt
    have hs : ContDiffAt ℝ ∞ (h ∘ c.symm) z := (sh.contMDiffAt.comp z ci).contDiffAt
    exact (ContDiffAt.comp (g:=f ∘ c.symm) (f:=Prod.snd) (p,z) fs contDiffAt_snd).add
      (contDiffAt_fst.mul (ContDiffAt.comp (g:=h ∘ c.symm) (f:=Prod.snd) (p,z) hs contDiffAt_snd))
  have zG : G 0=f := by ext y;simp [G]
  have original (y:Y) (hy:y∈K \ N) : spinSurfaceRegularAt f y := by
    by_contra bad
    exact hy.2 (each ⟨y,hy.1,bad⟩)
  have preserve := spin_surface_compact_regular_stability G joint (ck.diff on) (p:=0) (zG ▸ original)
  obtain ⟨q,qp,safe⟩ := Metric.mem_nhds_iff.mp preserve
  obtain ⟨B,bound⟩ := ch.exists_bound_of_continuousOn sh.continuous.continuousOn
  let b := max B 0+1
  have bp : 0<b := by dsimp [b];positivity
  obtain ⟨t,⟨tp,ts⟩,sep⟩ := spin_avoid_finite_height_collisions (fun i:C=>f i) k ik
    (lt_min qp (show 0<(r/2)/b from div_pos (half_pos rp) bp))
  have regout := safe (show t∈ball (0:ℝ) q by simpa [Real.dist_eq,abs_of_pos tp] using lt_of_lt_of_le ts (min_le_left _ _))
  have eqg (y:Y) (i:C) (eq : h =ᶠ[𝓝 y] (fun _=>k i)) : G t =ᶠ[𝓝 y] (fun w=>f w+t*k i) :=
    eq.mono (fun w ew=>congrArg (fun a=>f w+t*a) ew)
  have regs (y:Y) (hy:y∈K) : spinSurfaceRegularAt (G t) y ↔ spinSurfaceRegularAt f y := by
    by_cases hn : y∈N
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hn
      exact spin_height_constant_germ_regular (eqg y i (mem_interior_iff_mem_nhds.mp hi))
    · exact iff_of_true (regout y ⟨hy,hn⟩) (original y ⟨hy,hn⟩)
  have outside (y:Y) (hy:y∉tsupport h) : G t =ᶠ[𝓝 y] f := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with w hw
    change h w=0 at hw
    simp [G,hw]
  have zeros (y:Y) (fy:f y=0) : G t =ᶠ[𝓝 y] f :=
    outside y (fun mem=>by have v : r/2< |f y| := sup mem;rw [fy,abs_zero] at v;linarith)
  refine ⟨G t,sf.add (contMDiff_const.mul sh),zeros,?_,regs,?_,?_⟩
  · intro y
    by_cases mem : y∈tsupport h
    · have fr : r/2 < |f y| := sup mem
      have hb : |h y|≤b := (show |h y|≤B by simpa using bound y mem).trans (by dsimp [b];linarith [le_max_left B 0])
      have tb : t*b<r/2 := (lt_div_iff₀ bp).mp (lt_of_lt_of_le ts (min_le_right _ _))
      have small : |t*h y|<r/2 := by rw [abs_mul,abs_of_pos tp];exact (mul_le_mul_of_nonneg_left hb tp.le).trans_lt tb
      constructor
      · intro zero
        have eq : f y= -(t*h y) := eq_neg_of_add_eq_zero_left zero
        rw [eq,abs_neg] at fr
        linarith
      · intro zero
        rw [zero,abs_zero] at fr
        linarith
    · rw [(outside y mem).eq_of_nhds]
  · intro y hy
    by_cases hn : y∈N
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hn
      exact spin_height_constant_germ_morse (eqg y i (mem_interior_iff_mem_nhds.mp hi)) (m y hy)
    · obtain ⟨a,ys,dn⟩ := regout y ⟨hy,hn⟩
      refine ⟨a,ys,fun z=>False.elim (dn ?_)⟩
      rw [←toDual_gradient,z,map_zero]
  · intro x hx y hy eq
    let i : C := ⟨x,hx.1,fun reg=>hx.2 ((regs x hx.1).mpr reg)⟩
    let j : C := ⟨y,hy.1,fun reg=>hy.2 ((regs y hy.1).mpr reg)⟩
    apply congrArg (fun u:C=>(u:Y)) (@sep i j ?_)
    exact ((eqg x i (slope i)).eq_of_nhds.symm.trans eq).trans (eqg y j (slope j)).eq_of_nhds
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_morse_distinct_critical_heights
