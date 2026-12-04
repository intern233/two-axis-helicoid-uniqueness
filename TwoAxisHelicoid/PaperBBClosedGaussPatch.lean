import TwoAxisHelicoid.PaperGaussPatchProper
import TwoAxisHelicoid.PaperPhysicalLevelArms
import Mathlib.Analysis.Complex.OpenMapping

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- One closed Gauss half-plane in physical end coordinates. Its real
separator is zero exactly on its finite straight boundary, positive in
its branch and negative on the other one. Either sign of log |g| can
be used after subtracting the regular boundary value. -/
structure BBClosedGaussPatch (M : Type*) [TopologicalSpace M] (W : M→ℂ) where
  param : ℂ→M
  separator : M→ℝ
  continuous_separator : Continuous separator
  closed_param : IsClosedEmbedding (({z : ℂ | 0≤z.re}).domRestrict param)
  closed_image : param '' {z : ℂ | 0≤z.re} = {x : M | 0≤separator x}
  boundary : Set.range (fun t : ℝ => param (t*I)) = {x : M | separator x=0}
  holomorphic : DiffContOnCl ℂ (W ∘ param) {z : ℂ | 0<z.re}

private theorem closed_gauss_halfplane_omits_disk {M : Type*} [TopologicalSpace M]
    {W : M→ℂ} (inj : Function.Injective W) (P Q : BBClosedGaussPatch M W)
    (dis : Disjoint (P.param '' {z : ℂ | 0≤z.re}) (Q.param '' {z : ℂ | 0≤z.re})) :
    ∃ (a : ℂ) (d : ℝ),0<d ∧ ∀ z : ℂ, 0≤z.re → d≤‖W (P.param z)-a‖ := by
  let H := {z : ℂ | 0<z.re}
  let f := W ∘ Q.param
  have one : (1:ℂ)∈H := by simp [H]
  have oh : IsOpen H := isOpen_lt continuous_const continuous_re
  have dh : AnalyticAt ℂ f 1 := Q.holomorphic.differentiableOn.analyticAt (oh.mem_nhds one)
  have no : ¬∀ᶠ z in 𝓝 (1:ℂ),f z=f 1 := by
    intro eq
    have e : ∀ᶠ z in 𝓝[≠] (1:ℂ), z≠1 ∧ z∈H ∧ f z=f 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (oh.mem_nhds one),
        eq.filter_mono nhdsWithin_le_nhds] with z ne hz val using ⟨ne,hz,val⟩
    obtain ⟨z,ne,hz,val⟩ := e.exists
    apply ne
    let zz : {u : ℂ | 0≤u.re} := ⟨z,(show 0<z.re from hz).le⟩
    let oo : {u : ℂ | 0≤u.re} := ⟨1,by simp⟩
    have sq : zz=oo := Q.closed_param.injective (inj val)
    exact congrArg Subtype.val sq
  have openAt := dh.eventually_constant_or_nhds_le_map_nhds.resolve_left no
  have inN : f '' H∈𝓝 (f 1) := openAt (image_mem_map (oh.mem_nhds one))
  obtain ⟨d,dp,sub⟩ := Metric.mem_nhds_iff.mp inN
  refine ⟨f 1,d,dp,?_⟩
  intro z hz
  by_contra! miss
  have touch : W (P.param z)∈ball (f 1) d := by simpa [mem_ball,dist_eq_norm] using miss
  obtain ⟨v,hv,val⟩ := sub touch
  have memq : P.param z∈Q.param '' {u : ℂ | 0≤u.re} := ⟨v,(show 0<v.re from hv).le,inj val⟩
  exact Set.disjoint_left.mp dis ⟨z,hz,rfl⟩ memq

/-- The analytic part of BB §4.3 for a genuine closed Gauss branch.
Only levelwise eventual exclusion of its *finite boundary* is needed.
Every sufficiently high positive and negative physical level is connected
across the two sides. -/
theorem BBClosedGaussPatch.height_proper {M : Type*} [TopologicalSpace M]
    {W : M→ℂ} (cw : Continuous W) (inj : Function.Injective W) (P Q : BBClosedGaussPatch M W)
    (dis : Disjoint (P.param '' {z : ℂ | 0≤z.re}) (Q.param '' {z : ℂ | 0≤z.re}))
    (ends : ∀ c : ℝ,∃ K : Set M,IsCompact K ∧ ∀ x : M,(W x).re=c → x∉K → P.separator x≠0)
    {B : ℝ} (high : ∀ c : ℝ, B < |c| → ∃ A : Set M, IsPreconnected A ∧
      (∀ x∈A,(W x).re=c) ∧ (∃ p∈A,P.separator p≤0) ∧ (∃ q∈A,0≤P.separator q)) :
    ∀ L : ℝ,∃ R : ℝ,∀ z : ℂ,0≤z.re → R≤‖z‖ → L≤‖W (P.param z)‖ := by
  obtain ⟨a,d,dp,away⟩ := closed_gauss_halfplane_omits_disk inj P Q dis
  let line (t : ℝ) := P.param (t*I)
  have cline : Continuous line := by
    let e (t : ℝ) : {z : ℂ | 0≤z.re} := ⟨(t:ℂ)*I,by simp⟩
    have ce : Continuous e := (continuous_ofReal.mul continuous_const).subtype_mk _
    exact P.closed_param.continuous.comp ce
  have sep (t : ℝ) : P.separator (line t)=0 := by
    have m : line t∈Set.range line := ⟨t,rfl⟩
    rw [show Set.range line={x : M | P.separator x=0} from P.boundary] at m
    exact m
  have att (c : ℝ) (far : B < |c|) : ∃ t : ℝ,(W (line t)).re=c := by
    obtain ⟨A,conn,level,lo,hi⟩ := high c far
    apply boundary_height_attained_on_crossing_level conn level P.continuous_separator.continuousOn ⟨lo,hi⟩
    intro x _ eq
    exact P.boundary.symm ▸ eq
  apply gauss_patch_coordinate_proper_of_height_levels P.holomorphic dp away (continuous_re.comp (cw.comp cline))
  · intro L
    let c := max (max B L) 0+1
    have hc : max B L<c := by dsimp [c]; linarith [le_max_left (max B L) 0]
    obtain ⟨t,eq⟩ := att c ((le_max_left B L).trans_lt (hc.trans_le (le_abs_self _)))
    exact ⟨t,eq ▸ (le_max_right B L).trans_lt hc⟩
  · intro L
    let c := -(max (max B (-L)) 0+1)
    have hc : max B (-L)< -c := by dsimp [c]; linarith [le_max_left (max B (-L)) 0]
    obtain ⟨t,eq⟩ := att c ((le_max_left B (-L)).trans_lt (hc.trans_le (neg_le_abs _)))
    exact ⟨t,by change (W (line t)).re<L; rw [eq]; linarith [le_max_right B (-L)]⟩
  · exact gauss_boundary_bounded_level_crossings (h:=fun x : M=>(W x).re) (line:=line) (I:={x : M | P.separator x≠0}) (fun t ne=>ne (sep t))
      (closed_gauss_branch_boundary_escapes P.closed_param) ends

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BBClosedGaussPatch.height_proper
