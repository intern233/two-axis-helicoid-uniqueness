import TwoAxisHelicoid.PaperAngularLevelContinuity
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology

/-- An open set in the complex plane contains points directly above
and below each of its points with exactly the same real coordinate. -/
private theorem open_image_same_real_level {U : Set ℂ} (ou : IsOpen U) {w : ℂ} (hw : w∈U) :
    (∃ z∈U,z.re=w.re ∧ w.im<z.im) ∧ (∃ z∈U,z.re=w.re ∧ z.im<w.im) := by
  let g := fun t:ℝ => w+(t:ℂ)*I
  have cg : Continuous g := continuous_const.add (continuous_ofReal.mul continuous_const)
  have at0 : g 0=w := by simp [g]
  obtain ⟨r,rp,inside⟩ := Metric.mem_nhds_iff.mp ((ou.preimage cg).mem_nhds (show (0:ℝ)∈g ⁻¹' U from show g 0∈U by rw [at0]; exact hw))
  have hi : r/2 ∈ ball (0:ℝ) r := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos rp)]; linarith
  have lo : -(r/2) ∈ ball (0:ℝ) r := by rw [mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos (half_pos rp)]; linarith
  refine ⟨⟨g _,inside hi,?_,?_⟩,⟨g _,inside lo,?_,?_⟩⟩ <;>
    simp [g,mul_re,mul_im] <;> linarith

/-- A physical complex height on a strip separates its two boundary
circles in log coordinates when each angular height profile is strictly
increasing onto the real line and the complex image of the interior
is open. The conjugate height along the unique real-height leaf acquires
global injectivity without assuming differentiability of a leaf inverse. -/
theorem open_complex_height_separates_log_radii {a b : ℝ} (ab : a<b) (W : ℝ×ℝ → ℂ)
    (cw : ContinuousOn W (Icc a b ×ˢ univ))
    (mono : ∀ x∈Icc a b, StrictMono (fun t:ℝ => (W (x,t)).re))
    (onto : ∀ x∈Icc a b, Surjective (fun t:ℝ => (W (x,t)).re))
    (op : IsOpen (W '' (Ioo a b ×ˢ univ))) (t v : ℝ) :
    W (a,t) ≠ W (b,v) := by
  intro same
  let J := Icc a b
  let c := (W (a,t)).re
  let u := fun (x:J) (s:ℝ) => (W (x.1,s)).re
  have cu (s:ℝ) : Continuous (fun x:J => u x s) := by
    have h : Continuous (fun x:J => W (x.1,s)) :=
      cw.comp_continuous (continuous_subtype_val.prodMk continuous_const) (fun x => ⟨x.2,mem_univ _⟩)
    exact continuous_re.comp h
  obtain ⟨θ,ct,ev,unique⟩ := continuous_unique_angle_of_monotone_profiles u cu
    (fun x => mono _ x.2) (fun x => onto _ x.2) c
  let ψ := fun x:ℝ => if hx:x∈J then θ ⟨x,hx⟩ else 0
  have ψeq (x:ℝ) (hx:x∈J) : ψ x=θ ⟨x,hx⟩ := dite_eq_left hx
  have cp : ContinuousOn ψ J := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ct.congr (fun x => (ψeq x x.2).symm)
  let g := fun x:ℝ => (W (x,ψ x)).im
  have cg : ContinuousOn g J := continuous_im.comp_continuousOn (cw.comp
    (continuousOn_id.prodMk cp) (fun x hx => ⟨hx,mem_univ _⟩))
  have flat (x) (hx:x∈J) : (W (x,ψ x)).re=c := by rw [ψeq _ hx]; exact ev ⟨x,hx⟩
  have leaf (p : ℝ×ℝ) (hp:p.1∈J) (z:(W p).re=c) : ψ p.1=p.2 := by
    rw [ψeq _ hp]
    exact (unique ⟨p.1,hp⟩ p.2 z).symm
  have osc (m) (hm:m∈Ioo a b) : (∃ x∈Ioo a b,g m<g x) ∧ (∃ x∈Ioo a b,g x<g m) := by
    obtain ⟨⟨_,⟨up,hup,rfl⟩,ru,iu⟩,⟨_,⟨dn,hdn,rfl⟩,rd,idn⟩⟩ := open_image_same_real_level op
      (show W (m,ψ m)∈W '' (Ioo a b ×ˢ univ) from ⟨_,⟨hm,mem_univ _⟩,rfl⟩)
    have ru' := leaf up (Ioo_subset_Icc_self hup.1) (ru.trans (flat _ (Ioo_subset_Icc_self hm)))
    have rd' := leaf dn (Ioo_subset_Icc_self hdn.1) (rd.trans (flat _ (Ioo_subset_Icc_self hm)))
    exact ⟨⟨up.1,hup.1,by simpa only [g,ru'] using iu⟩,⟨dn.1,hdn.1,by simpa only [g,rd'] using idn⟩⟩
  have ga := leaf (a,t) (left_mem_Icc.mpr ab.le) rfl
  have gb := leaf (b,v) (right_mem_Icc.mpr ab.le) (congrArg Complex.re same.symm)
  apply real_interval_coordinate_separates_ends ab cg osc
  simpa only [g,ga,gb] using congrArg Complex.im same

end TwoAxisHelicoid.Paper
