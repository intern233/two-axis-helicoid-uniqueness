import TwoAxisHelicoid.PaperBothTrueSpatialHalfTurnsActByExactConjugationsInOnePhysicalPunctureCoordinate
import Mathlib.Analysis.Complex.Convex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Function
open scoped Topology

private theorem preconnected_sign {M : Type*} [TopologicalSpace M] {A : Set M}
    {H : M → ℝ} (conn : IsPreconnected A) (cont : ContinuousOn H A)
    (miss : ∀ p ∈ A, H p ≠ 0) {p q : M} (hp : p ∈ A) (hq : q ∈ A) :
    0 < H p ↔ 0 < H q := by
  have one {v w : M} (hv : v ∈ A) (hw : w ∈ A) (h : 0 < H v) : 0 < H w := by
    by_contra! neg
    obtain ⟨y,hy,zero⟩ := conn.intermediate_value hw hv cont (show 0 ∈ Icc (H w) (H v) from ⟨neg,h.le⟩)
    exact miss y hy zero
  exact ⟨one hp hq,one hq hp⟩

/-- On a punctured material end, two paths in the same open projected
half-plane leaving one regular axis point enter the same side of its cut.
The paths may return to the projected axis at different material points. -/
theorem based_material_paths_entering_one_open_projected_halfplane_have_the_same_cut_sign
    {M : Type*} [TopologicalSpace M] {U : Set M} (op : IsOpen U)
    {H V : M → ℝ} (hc : ContinuousOn H U)
    (off : ∀ q ∈ U, 0 < V q → H q ≠ 0)
    {p : M} (inside : p ∈ U) (k : OpenPartialHomeomorph M ℂ) (kp : p ∈ k.source)
    (proj : ∀ q ∈ k.source, (k q).im = V q) {g f : C(unitInterval,M)}
    (g0 : g 0 = p) (f0 : f 0 = p)
    (gU : ∀ t, g t ∈ U) (fU : ∀ t, f t ∈ U)
    (gu : ∀ t ∈ Ioo (0:unitInterval) 1, 0 < V (g t))
    (fu : ∀ t ∈ Ioo (0:unitInterval) 1, 0 < V (f t))
    (g1 : H (g 1) ≠ 0) (f1 : H (f 1) ≠ 0) :
    0 < H (g 1) ↔ 0 < H (f 1) := by
  let B := k.target ∩ k.symm ⁻¹' U
  have bnh : B ∈ 𝓝 (k p) := inter_mem (k.open_target.mem_nhds (k.map_source kp))
    ((k.continuousAt_symm (k.map_source kp)).eventually (op.mem_nhds (by rw [k.left_inv kp]; exact inside)))
  obtain ⟨r,rp,rb⟩ := Metric.mem_nhds_iff.mp bnh
  let T := ball (k p) r ∩ {w : ℂ | 0 < w.im}
  have cv : Convex ℝ T := (convex_ball _ _).inter (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear _)
  let J := k.symm '' T
  have jt : T ⊆ k.target := fun _ t => (rb t.1).1
  have ju : J ⊆ U := by rintro _ ⟨w,t,rfl⟩; exact (rb t.1).2
  have jn : ∀ q ∈ J, H q ≠ 0 := by
    rintro _ ⟨w,t,rfl⟩
    apply off _ ((rb t.1).2)
    rw [←proj _ (k.map_target (jt t)),k.right_inv (jt t)]
    exact t.2
  have jc : IsPreconnected J := cv.isPreconnected.image _ (k.continuousOn_symm.mono jt)
  have arm (u : C(unitInterval,M)) (at0 : u 0 = p) (tail : ∀ t, u t ∈ U)
      (upper : ∀ t ∈ Ioo (0:unitInterval) 1, 0 < V (u t))
      (endnz : H (u 1) ≠ 0) :
      ∃ q ∈ J, (0 < H (u 1) ↔ 0 < H q) := by
    let W := k.source ∩ k ⁻¹' ball (k p) r
    have wn : W ∈ 𝓝 p := inter_mem (k.open_source.mem_nhds kp)
      ((k.continuousAt kp).eventually (ball_mem_nhds _ rp))
    have un : u ⁻¹' W ∈ 𝓝 (0:unitInterval) := u.continuous.continuousAt (at0 ▸ wn)
    have zc : (0:unitInterval) ∈ closure (Ioo (0:unitInterval) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩
    obtain ⟨t,hw,ht⟩ := mem_closure_iff_nhds.mp zc _ un
    have qj : u t ∈ J := ⟨k (u t),⟨hw.2,by change 0 < (k (u t)).im; rw [proj _ hw.1]; exact upper t ht⟩,k.left_inv hw.1⟩
    let A := u '' Ioi (0:unitInterval)
    have ac : IsPreconnected A := isPreconnected_Ioi.image _ u.continuous.continuousOn
    have au : A ⊆ U := by rintro _ ⟨v,_,rfl⟩; exact tail v
    have an : ∀ x ∈ A, H x ≠ 0 := by
      rintro _ ⟨v,vt,rfl⟩
      rcases lt_or_eq_of_le (show v ≤ (1:unitInterval) from v.property.2) with less | rfl
      · exact off _ (tail v) (upper v ⟨vt,less⟩)
      · exact endnz
    exact ⟨_,qj,preconnected_sign ac (hc.mono au) an ⟨1,show (0:ℝ)<1 by norm_num,rfl⟩ ⟨t,ht.1,rfl⟩⟩
  obtain ⟨x,hx,sx⟩ := arm g g0 gU gu g1
  obtain ⟨y,hy,sy⟩ := arm f f0 fU fu f1
  exact sx.trans ((preconnected_sign jc (hc.mono ju) jn hx hy).trans sy.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.based_material_paths_entering_one_open_projected_halfplane_have_the_same_cut_sign
