import TwoAxisHelicoid.PaperOriginalCurvatureSamplesAreSimultaneouslyDenseAlongEveryCompactSingularInterval
import TwoAxisHelicoid.SurfacePositiveDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Zoom into a true singular interval of the original blowdown by a
strict diagonal of the *original* surfaces, retaining the freedom to
impose another countable family of eventual tests. Every growing
normalized axial segment is uniformly filled by true high-curvature marks. -/
theorem true_original_axial_singular_interval_gives_a_whole_line_of_curvature_on_a_strict_diagonal
    (s:PaperSurface)(m:E3){a:ℕ→ℝ}(positive:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    {l:Filter ℕ}[NeBot l](finer:l≤atTop){d:ℝ}(_dp:0<d)
    (sing:∀t∈Icc (-d) d,∀V∈𝓝 (t • m),∀B:ℝ,∀ᶠ i in l,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (good:ℕ→ℕ→Prop)(tests:∀n,∀ᶠ i in l,good n i):
    ∃j:ℕ→ℕ,StrictMono j ∧ (∀n,good n (j n)) ∧
      let D:=fun n:ℕ=>(n:ℝ)+1
      let b:=fun n=>D n*a (j n)
      (∀n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧ ∀n:ℕ,∀t:ℝ,|t|≤D n*d→
        ∃p:s.carrier,dist (b n • coordinateToEuclidean (s.position p)) (t • m)<1/D n ∧
          D n<surfaceCurvatureScale (fun q=>b n • s.position q) p:=by
  let D:=fun n:ℕ=>(n:ℝ)+1
  let X:=coordinateToEuclidean ∘ s.position
  let K:=(fun t:ℝ=>t • m) '' Icc (-d) d
  have kc:IsCompact K:=isCompact_Icc.image (continuous_id.smul continuous_const)
  let A:=fun i (p:s.carrier)=>surfaceCurvatureScale (fun q=>a i • s.position q) p
  let Q:=fun n i=>good n i ∧ a i<1/(D n)^2 ∧ ∀x∈K,∃p:s.carrier,dist (a i • X p) x<1/(D n)^2 ∧ (D n)^2<A i p
  have Dp(n:ℕ):0<D n:=by dsimp [D];positivity
  have rows(n:ℕ):∀ᶠ i in l,Q n i:=by
    have ep:0<1/(D n)^2:=one_div_pos.mpr (sq_pos_of_pos (Dp n))
    have all:=high_original_curvature_samples_eventually_cover_every_compact_singular_set
      (fun i p=>a i • X p) A kc (by rintro _ ⟨t,ht,rfl⟩;exact sing t ht) ep ((D n)^2)
    exact (tests n).and (((shr.mono_left finer).eventually_lt_const ep).and all)
  obtain ⟨j,mono,row⟩:=strict_original_diagonal_for_countably_many_scale_windows finer Q rows
  let b:=fun n=>D n*a (j n)
  have bp(n:ℕ):0<b n:=mul_pos (Dp n) (positive _)
  have factor(n:ℕ):D n*(1/(D n)^2)=1/D n:=by field_simp [(Dp n).ne']
  refine ⟨j,mono,fun n=>(row n).1,bp,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=b) (tendsto_const_nhds (x:=(0:ℝ))) tendsto_one_div_add_atTop_nhds_zero_nat
    · exact .of_forall fun n=>(bp n).le
    · exact .of_forall fun n=>(mul_lt_mul_of_pos_left (row n).2.1 (Dp n)).le.trans_eq (factor n)
  · intro n t inside
    let v:=t/D n
    have vd:|v|≤d:=by dsimp only [v];rw [abs_div,abs_of_pos (Dp n),div_le_iff₀ (Dp n)];simpa only [mul_comm] using inside
    have vk:v • m∈K:=mem_image_of_mem _ (abs_le.mp vd)
    obtain ⟨p,near,high⟩:=(row n).2.2 _ vk
    have real:D n*v=t:=by dsimp [v];field_simp [(Dp n).ne']
    have distEq:dist (b n • X p) (t • m)=D n*dist (a (j n) • X p) (v • m):=by
      change dist ((D n*a (j n)) • X p) (t • m)=_
      rw [←smul_smul,←real,←smul_smul,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (Dp n).le,dist_eq_norm]
    have scaled(k:ℝ)(kp:0<k):surfaceCurvatureScale (fun q=>k • s.position q) p=surfaceCurvatureScale s.position p/k:=by
      simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal kp 0 p
    have cur:D n*surfaceCurvatureScale (fun q=>b n • s.position q) p=A (j n) p:=by
      dsimp only [A];rw [scaled _ (bp n),scaled _ (positive _)]
      dsimp only [b];field_simp [(Dp n).ne',(positive _).ne']
    refine ⟨p,distEq ▸ (mul_lt_mul_of_pos_left near (Dp n)).trans_eq (factor n),?_⟩
    rw [←cur] at high
    exact (mul_lt_mul_iff_right₀ (Dp n)).mp (by simpa only [pow_two] using high)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_original_axial_singular_interval_gives_a_whole_line_of_curvature_on_a_strict_diagonal

