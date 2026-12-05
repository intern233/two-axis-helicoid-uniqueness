import TwoAxisHelicoid.PaperOnEveryComplexLineAResidualSetHasInfiniteValenceAtAnyIsolatedEssentialSingularity
import TwoAxisHelicoid.PaperFiniteNodalDomainsOnAnyPlanarPatchOfAnActualAnalyticHeightBoundItsEntireFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- Finite valence on even a single nonempty interval of prescribed
values on any one complex affine line detects meromorphic extension.
The radius of finite valence may depend on the value. -/
theorem finite_valence_on_one_affine_interval_gives_meromorphicity_at_a_puncture
    {t:ℝ}(tp:0<t)(H:ℂ→ℂ)(an:AnalyticOnNhd ℂ H {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (a b:ℂ)(bn:b≠0){l h:ℝ}(lh:l<h)
    (finite:∀y∈Ioo l h,∃d>0,{z:ℂ|0<‖z‖ ∧ ‖z‖< min t d ∧ H z=a+b*(y:ℂ)}.Finite):
    MeromorphicAt H 0:=by
  by_contra no
  obtain ⟨G,_,dg,values⟩:=every_complex_line_has_a_residual_set_of_infinite_valence_at_an_isolated_essential_singularity tp H an no a b bn
  obtain ⟨y,inG,inside⟩:=dg.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr lh)
  obtain ⟨d,dp,bound⟩:=finite y inside
  exact values y inG d dp bound

/-- A finite planar cover is needed only on one real level near a
puncture. Finitely many sign components on each chart imply meromorphic
extension even when the chosen real level contains critical points. -/
theorem finite_signed_planar_coverage_of_one_real_level_gives_meromorphic_extension_at_a_puncture
    {t d:ℝ}(tp:0<t)(dp:0<d)(H:ℂ→ℂ)(an:AnalyticOnNhd ℂ H {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (c:ℝ){ι:Type*}[Finite ι](f:ι→Schoenflies.Plane→ℂ)(emb:∀i,IsOpenEmbedding (f i))
    (into:∀i,range (f i)⊆{z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (plus:∀i,((connectedComponentIn {p:Schoenflies.Plane | c<(H (f i p)).re}) '' {p | c<(H (f i p)).re}).Finite)
    (minus:∀i,((connectedComponentIn {p:Schoenflies.Plane | (H (f i p)).re<c}) '' {p | (H (f i p)).re<c}).Finite)
    (cover:∀z:ℂ,0<‖z‖→‖z‖< min t d→(H z).re=c→∃i,z∈range (f i)):
    MeromorphicAt H 0:=by
  classical
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
  by_cases non:∃a∈Ω,∃b∈Ω,H a≠H b
  · apply finite_valence_on_one_affine_interval_gives_meromorphicity_at_a_puncture tp H an (c:ℂ) I I_ne_zero (show (0:ℝ)<1 by norm_num)
    intro y _
    let w:ℂ:=(c:ℂ)+I*(y:ℂ)
    have realw:w.re=c:=by simp [w]
    have fin (i:ι):{p:Schoenflies.Plane|H (f i p)=w}.Finite:=
      finite_signed_nodal_domains_on_a_planar_patch_of_a_nonconstant_holomorphic_height_give_finite_full_fibers
        (complex_open_annulus_isPreconnected (le_refl (0:ℝ))) H an non (f i) (emb i) (into i) w (by simpa only [realw] using plus i) (by simpa only [realw] using minus i)
    refine ⟨d,dp,(finite_iUnion fun i=>(fin i).image (f i)).subset ?_⟩
    rintro z ⟨zp,zt,hz⟩
    change H z=w at hz
    obtain ⟨i,p,rfl⟩:=cover z zp zt ((congrArg Complex.re hz).trans realw)
    exact mem_iUnion.mpr ⟨i,p,hz,rfl⟩
  · let x:ℂ:=((t/2:ℝ):ℂ)
    have xp:x∈Ω:=by
      change 0<‖((t/2:ℝ):ℂ)‖ ∧ ‖((t/2:ℝ):ℂ)‖<t
      rw [norm_real,Real.norm_eq_abs,abs_of_pos (half_pos tp)]
      exact ⟨half_pos tp,half_lt_self tp⟩
    apply (MeromorphicAt.const (H x) (0:ℂ)).congr
    have rad:{z:ℂ|‖z‖<t}∈𝓝 (0:ℂ):=(isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using tp)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds rad] with z zn zr
    exact not_ne_iff.mp (fun ne=>non ⟨x,xp,z,⟨norm_pos_iff.mpr (show z≠0 from zn),zr⟩,ne⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_valence_on_one_affine_interval_gives_meromorphicity_at_a_puncture
#print axioms TwoAxisHelicoid.Paper.finite_signed_planar_coverage_of_one_real_level_gives_meromorphic_extension_at_a_puncture
