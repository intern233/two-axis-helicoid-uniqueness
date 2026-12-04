import TwoAxisHelicoid.PaperDyadicPhysicalPathConcatenation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal
/-- The genuine short-path relation suffices for curvature point selection.
The original metric completeness and any chord-arc comparison between
intrinsic and extrinsic distance are unnecessary. -/
theorem short_physical_path_curvature_selection {M:Type*}[TopologicalSpace M](X:M→E3)(K:M→ℝ)
    (p:M)(pos:0<K p)(bounded:∃B:ℝ,∀q:M,dist (X q) (X p)≤(K p)⁻¹/16 → K q≤B):
    ∃q:M,K p≤K q ∧ HasShortPhysicalPath X p q ((K p)⁻¹/16) ∧
      ∀z:M,HasShortPhysicalPath X q z ((K q)⁻¹/32) → K z≤2*K q:=by
  obtain ⟨B,bd⟩:=bounded
  let R(q:M):ℝ:=(K q)⁻¹/16
  have pick(n:ℕ)(q:M)(kp:0<K q)(loc:dist (X q) (X p)≤R p-R q)(high:B<2^n*K q):
      ∃z:M,K q≤K z ∧ HasShortPhysicalPath X q z (R q) ∧
        ∀w:M,HasShortPhysicalPath X z w ((K z)⁻¹/32) → K w≤2*K z:=by
    induction n generalizing q with
    | zero =>
      have r:0<R q:=div_pos (inv_pos.mpr kp) (by norm_num)
      exact False.elim ((not_lt_of_ge (bd q (loc.trans (sub_le_self _ r.le)))) (by simpa using high))
    | succ n ih =>
      by_cases okay:∀w:M,HasShortPhysicalPath X q w ((K q)⁻¹/32) → K w≤2*K q
      · refine ⟨q,le_rfl,⟨Path.refl q,0,by change 0≤(K q)⁻¹/16;positivity,?_⟩,okay⟩
        exact LipschitzWith.const (X q)
      · push Not at okay
        obtain ⟨t,edge,twice⟩:=okay
        have kt:0<K t:=lt_trans (mul_pos (by norm_num) kp) twice
        have small:R t≤R q/2:=by
          dsimp [R]
          have h:(K t)⁻¹≤(2*K q)⁻¹:=inv_anti₀ (by positivity) twice.le
          rw [mul_inv_rev] at h
          linarith
        have step:(K q)⁻¹/32=R q/2:=by dsimp [R];ring
        have d:dist (X t) (X q)≤R q/2:=step ▸ edge.dist_le
        have loc':dist (X t) (X p)≤R p-R t:=(dist_triangle _ (X q) _).trans (by linarith)
        have high':B<2^n*K t:=by
          rw [pow_succ] at high
          have h:=mul_lt_mul_of_pos_left twice (show (0:ℝ)<2^n by positivity)
          linarith
        obtain ⟨z,inc,tail,stable⟩:=ih t kt loc' high'
        refine ⟨z,(by linarith:K q≤K t).trans inc,?_,stable⟩
        have join:HasShortPhysicalPath X q z (2*(R q/2)):=(edge.mono step.le).trans_double (tail.mono small)
        simpa only [show 2*(R q/2)=R q by ring] using join
  obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (B/K p) (by norm_num:(1:ℝ)<2)
  exact pick n p pos (by simp) ((div_lt_iff₀ pos).mp h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.short_physical_path_curvature_selection
