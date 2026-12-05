import TwoAxisHelicoid.PaperSpinMorseGermTranslation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold Gradient SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type}[TopologicalSpace Y][T2Space Y][ChartedSpace ℂ Y][IsManifold 𝓘(ℂ) ω Y]

/-- Separate the critical heights capable of merging lower components by an
arbitrarily small compactly supported perturbation. At each resulting
nonminimum critical point the original exhaustion changes by a constant germ
only, so its genuine first and second derivative geometry is preserved.
The original function may have degenerate critical points and whole curves of minima. -/
theorem split_isolated_nonminimum_critical_values_with_original_germs {K:Set Y}(compact:IsCompact K)
    (f:Y→ℝ)(sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)(ε:ℝ)(ep:0<ε)
    (fin:(K∩{y|¬spinSurfaceRegularAt f y ∧ ¬IsLocalMin f y}).Finite)
    (isol:∀p∈K,¬spinSurfaceRegularAt f p→¬IsLocalMin f p→∀ᶠ z in 𝓝 p,¬spinSurfaceRegularAt f z→z=p):
    ∃g:Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧ (∀y,|g y-f y|<ε) ∧
      Set.InjOn g (K∩{y|¬spinSurfaceRegularAt g y ∧ ¬IsLocalMin g y}) ∧
      ∀y∈K,¬spinSurfaceRegularAt g y→¬IsLocalMin g y→
        ¬spinSurfaceRegularAt f y ∧ ¬IsLocalMin f y ∧ ∃u:ℝ,g=ᶠ[𝓝 y] (fun w=>f w+u):=by
  classical
  let C:=K∩{y|¬spinSurfaceRegularAt f y ∧ ¬IsLocalMin f y}
  let _:Fintype C:=fin.fintype
  let O:=(closure {y|¬spinSurfaceRegularAt f y ∧ y∉C})ᶜ
  have inc(i:C):(i:Y)∈O:=by
    intro close
    obtain ⟨y,⟨bad,skip⟩,only⟩:=((mem_closure_iff_frequently.mp close).and_eventually
      (isol i i.property.1 i.property.2.1 i.property.2.2)).exists
    exact skip (only bad ▸ i.property)
  let k(i:C):ℝ:=((Fintype.equivFin C i).val:ℝ)
  have ik:Injective k:=by
    intro i j eq
    apply (Fintype.equivFin C).injective
    apply Fin.ext
    dsimp [k] at eq
    exact_mod_cast eq
  obtain ⟨h,sh,ch,support,offset⟩:=spin_finite_marked_height_offset (fun i:C=>(i:Y))
    Subtype.val_injective isClosed_closure.isOpen_compl inc k
  let G:=fun (t:ℝ)(y:Y)=>f y+t*h y
  let V:=⋃i:C,interior {y:Y|h y=k i}
  have op:IsOpen V:=isOpen_iUnion (fun _=>isOpen_interior)
  have each(i:C):(i:Y)∈V:=mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (offset i)⟩
  have joint(a:Y)(p:ℝ)(z:ℂ)(hz:z∈(chartAt ℂ a).target):ContDiffAt ℝ ∞ (fun (w : ℝ × ℂ) => G w.1 ((chartAt ℂ a).symm w.2)) (p,z):=by
    let c:=chartAt ℂ a
    have ci:=smoothSurfaceChartInverse_at a hz
    have fs:ContDiffAt ℝ ∞ (f ∘ c.symm) z:=(sf.contMDiffAt.comp z ci).contDiffAt
    have hs:ContDiffAt ℝ ∞ (h ∘ c.symm) z:=(sh.contMDiffAt.comp z ci).contDiffAt
    exact (ContDiffAt.comp (g:=f ∘ c.symm) (f:=Prod.snd) (p,z) fs contDiffAt_snd).add
      (contDiffAt_fst.mul (ContDiffAt.comp (g:=h ∘ c.symm) (f:=Prod.snd) (p,z) hs contDiffAt_snd))
  let A:=(K∩tsupport h)\V
  have ac:IsCompact A:=(compact.inter_right (isClosed_tsupport h)).diff op
  have orig:∀z∈A,spinSurfaceRegularAt f z:=by
    rintro z ⟨⟨_,supp⟩,out⟩
    by_contra bad
    have miss:z∉C:=fun v=>out (each ⟨z,v⟩)
    exact (support supp) (subset_closure (show z∈{y|¬spinSurfaceRegularAt f y ∧ y∉C} from ⟨bad,miss⟩))
  have g0:G 0=f:=by ext w;simp [G]
  have stable:=spin_surface_compact_regular_stability G joint ac (p:=0) (by rw [g0];exact orig)
  obtain ⟨d,dp,safe⟩:=Metric.mem_nhds_iff.mp stable
  obtain ⟨B,bound⟩:=ch.exists_bound_of_continuousOn sh.continuous.continuousOn
  let b:=max B 0+1
  have bp:0<b:=by dsimp [b];positivity
  obtain ⟨t,⟨tp,ts⟩,sep⟩:=spin_avoid_finite_height_collisions (fun i:C=>f i) k ik (lt_min dp (div_pos ep bp))
  have keep:=safe (show t∈ball (0:ℝ) d by simpa [Real.dist_eq,abs_of_pos tp] using lt_of_lt_of_le ts (min_le_left _ _))
  have germ(y:Y)(i:C)(eq:h=ᶠ[𝓝 y] (fun _=>k i)):G t=ᶠ[𝓝 y] (fun w=>f w+t*k i):=eq.mono fun w hw=>congrArg (fun v=>f w+t*v) hw
  have mark(y:Y)(yk:y∈K)(critical:¬spinSurfaceRegularAt (G t) y)(no:¬IsLocalMin (G t) y):y∈C:=by
    have shift:∃u:ℝ,G t=ᶠ[𝓝 y] (fun w=>f w+u):=by
      by_cases inside:y∈V
      · obtain ⟨i,hi⟩:=mem_iUnion.mp inside
        exact ⟨_,germ y i (mem_interior_iff_mem_nhds.mp hi)⟩
      · have off:y∉tsupport h:=fun yes=>critical (keep y ⟨⟨yk,yes⟩,inside⟩)
        refine ⟨0,?_⟩
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with w hw
        change h w=0 at hw
        simp [G,hw]
    obtain ⟨u,add⟩:=shift
    refine ⟨yk,fun yes=>critical ((spin_height_constant_germ_regular add).mpr yes),?_⟩
    intro min
    apply no
    filter_upwards [add,min] with w eq le
    change G t y≤G t w
    rw [add.eq_of_nhds,eq]
    exact add_le_add_left le u
  refine ⟨G t,sf.add (contMDiff_const.mul sh),?_,?_,?_⟩
  · intro y
    have bh:|h y|≤b:=by
      by_cases inside:y∈tsupport h
      · have upper:=bound y inside
        change |h y|≤B at upper
        exact upper.trans (by dsimp [b];linarith [le_max_left B 0])
      · have zero:h y=0:=(notMem_tsupport_iff_eventuallyEq.mp inside).eq_of_nhds
        rw [zero,abs_zero];exact bp.le
    change |f y+t*h y-f y|<ε
    rw [add_sub_cancel_left,abs_mul,abs_of_pos tp]
    exact (mul_le_mul_of_nonneg_left bh tp.le).trans_lt ((lt_div_iff₀ bp).mp (ts.trans_le (min_le_right _ _)))
  · intro x hx y hy eq
    let i:C:=⟨x,mark x hx.1 hx.2.1 hx.2.2⟩
    let j:C:=⟨y,mark y hy.1 hy.2.1 hy.2.2⟩
    apply congrArg (fun v:C=>(v:Y)) (@sep i j ?_)
    exact ((germ x i (offset i)).eq_of_nhds.symm.trans eq).trans (germ y j (offset j)).eq_of_nhds
  · intro y yk crit no
    let i:C:=⟨y,mark y yk crit no⟩
    exact ⟨i.property.2.1,i.property.2.2,_,germ y i (offset i)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.split_isolated_nonminimum_critical_values_with_original_germs
