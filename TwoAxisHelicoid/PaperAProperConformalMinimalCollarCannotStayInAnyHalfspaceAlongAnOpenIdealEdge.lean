import TwoAxisHelicoid.PaperAOneSidedHarmonicHeightCannotHaveProperSuperharmonicSlabsOnARoundEndWindow
import TwoAxisHelicoid.PaperCKMRArbitraryConformalChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- Actual conformality and harmonicity of three coordinate functions,
and proper escape along a finite-width boundary window, preclude a
one-sided height bound along that window. No symmetry is required. -/
theorem a_proper_conformal_harmonic_window_cannot_have_nonnegative_height
    {a:ℝ}(ap:0<a)(x y h:ℂ→ℝ)
    (data:∀z:ℂ,z.re∈Ioc (0:ℝ) a → z.im∈Icc (-a) a →
      HarmonicAt x z ∧ HarmonicAt y z ∧ HarmonicAt h z ∧
      (planePartial 1 x z)^2+(planePartial 1 y z)^2+(planePartial 1 h z)^2=
        (planePartial I x z)^2+(planePartial I y z)^2+(planePartial I h z)^2 ∧
      (planePartial 1 x z)*(planePartial I x z)+(planePartial 1 y z)*(planePartial I y z)+
        (planePartial 1 h z)*(planePartial I h z)=0)
    (escape:∀B:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ → z.re<a → z.im∈Ioo (-a) a →
      B<x z*x z+y z*y z+h z*h z)
    (pos:∀z:ℂ,z.re∈Ioc (0:ℝ) a → z.im∈Icc (-a) a → 0≤h z):False:=by
  apply finite_width_end_window_excludes_a_one_sided_harmonic_height ap h (fun z zr zi=>(data z zr zi).2.2.1) pos
  intro H HP
  let d:=fun z=>x z*x z+y z*y z
  let F:=fun z=>Real.log (d z)-2*(h z*h z)
  have large(B:ℝ):∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ → z.re<a → z.im∈Ioo (-a) a → h z<H → B<d z:=by
    obtain ⟨δ,dp,far⟩:=escape (B+H^2)
    refine ⟨δ,dp,?_⟩
    intro z zr za zi small
    have hh:=pos z ⟨zr.1,za.le⟩ (Ioo_subset_Icc_self zi)
    have f:=far z zr za zi
    have bound:=mul_self_le_mul_self hh small.le
    dsimp [d];nlinarith
  refine ⟨F,?_,?_⟩
  · intro B
    obtain ⟨δ,dp,far⟩:=large (Real.exp (B+2*H^2))
    refine ⟨δ,dp,?_⟩
    intro z zr za zi small
    have pd:0<d z:=(Real.exp_pos _).trans (far z zr za zi small)
    have lg: B+2*H^2<Real.log (d z):=(Real.lt_log_iff_exp_lt pd).mpr (far z zr za zi small)
    have hh:=pos z ⟨zr.1,za.le⟩ (Ioo_subset_Icc_self zi)
    have bound:=mul_self_le_mul_self hh small.le
    dsimp [F];nlinarith
  · obtain ⟨δ,dp,far⟩:=large 1
    refine ⟨δ,dp,?_⟩
    intro z zr za zi small
    obtain ⟨hx,hy,hh,len,orth⟩:=data z ⟨zr.1,za.le⟩ (Ioo_subset_Icc_self zi)
    obtain ⟨an,lap⟩:=conformal_ckmr_laplacian_le_neg_height_energy hx hy hh len orth (far z zr za zi small).le
    refine ⟨an,lap.trans ?_⟩
    nlinarith [sq_nonneg (planePartial 1 h z),sq_nonneg (planePartial I h z)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_conformal_harmonic_window_cannot_have_nonnegative_height
