import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
def primaryAngularWindow (L:ℝ)(j:ℕ):Set ℂ:={z|L*((j+1:ℕ):ℝ)<z.re ∧ |z.im|<((j+1:ℕ):ℝ)^2/5}
def primaryQuadraticAngularHorn (L:ℝ):Set ℂ:={z|4*L<z.re ∧ |z.im|<z.re^2/(80*L^2)}
theorem primaryAngularWindow_open (L:ℝ)(j:ℕ):IsOpen (primaryAngularWindow L j):=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem quadratic_angular_horn_is_covered_by_linear_starting_windows {L:ℝ}(lp:0<L){z:ℂ}(hz:z∈primaryQuadraticAngularHorn L):
    ∃j:ℕ,z∈primaryAngularWindow L j:=by
  obtain ⟨zx,zy⟩:=hz
  let m:ℕ:=⌈z.re/(2*L)⌉₊
  have xp:0<z.re:=by linarith
  have a:=Nat.le_ceil (z.re/(2*L))
  have b:=Nat.ceil_lt_add_one ((div_pos xp (by positivity : 0<2*L)).le)
  change z.re/(2*L)≤(m:ℝ) at a
  change (m:ℝ)<z.re/(2*L)+1 at b
  have xl:z.re≤(m:ℝ)*(2*L):=(div_le_iff₀ (by positivity)).mp a
  have upper: (m:ℝ)*(2*L)<z.re+2*L:=by
    calc
      _ < (z.re/(2*L)+1)*(2*L):=mul_lt_mul_of_pos_right b (by positivity)
      _ = _:=by field_simp
  have mp:m≠0:=by intro e;rw [e,Nat.cast_zero,zero_mul] at xl;linarith
  obtain ⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero mp
  refine ⟨j,?_⟩
  change L*((j+1:ℕ):ℝ)<z.re ∧ |z.im|<((j+1:ℕ):ℝ)^2/5
  change m=j+1 at eq
  rw [←eq]
  refine ⟨by linarith,zy.trans_le ?_⟩
  have sq:=sq_le_sq₀ xp.le (mul_nonneg (Nat.cast_nonneg m) (by positivity)) |>.mpr xl
  apply (div_le_iff₀ (by positivity : 0<80*L^2)).mpr
  nlinarith [sq_nonneg ((m:ℝ)*L)]
theorem compatible_continuous_sections_on_quadratic_angular_windows_starting_at_linear_logarithmic_thresholds_glue_over_one_whole_quadratic_horn
    {Y:Type*}[TopologicalSpace Y]{L:ℝ}(lp:0<L)(defaultValue:Y)(f:∀j:ℕ,C(primaryAngularWindow L j,Y))
    (matchOn:∀i j z (hi:z∈primaryAngularWindow L i) (hj:z∈primaryAngularWindow L j),f i ⟨z,hi⟩=f j ⟨z,hj⟩):
    ∃F:ℂ→Y,ContinuousOn F (primaryQuadraticAngularHorn L) ∧
      ∀j z (hz:z∈primaryAngularWindow L j),F z=f j ⟨z,hz⟩:=by
  classical
  let F:ℂ→Y:=fun z=>if w:∃j,z∈primaryAngularWindow L j then f w.choose ⟨z,w.choose_spec⟩ else defaultValue
  have eq(j:ℕ)(z:ℂ)(hz:z∈primaryAngularWindow L j):F z=f j ⟨z,hz⟩:=by
    have w:∃i,z∈primaryAngularWindow L i:=⟨j,hz⟩
    rw [show F z=f w.choose ⟨z,w.choose_spec⟩ from dite_eq_left w]
    exact matchOn _ _ _ _ _
  refine ⟨F,?_,eq⟩
  intro z hz
  obtain ⟨j,hj⟩:=quadratic_angular_horn_is_covered_by_linear_starting_windows lp hz
  have cj:ContinuousOn F (primaryAngularWindow L j):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f j).continuous.congr (fun v=>(eq j v.val v.property).symm)
  exact (cj.continuousAt ((primaryAngularWindow_open L j).mem_nhds hj)).continuousWithinAt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_angular_horn_is_covered_by_linear_starting_windows
#print axioms TwoAxisHelicoid.Paper.compatible_continuous_sections_on_quadratic_angular_windows_starting_at_linear_logarithmic_thresholds_glue_over_one_whole_quadratic_horn
