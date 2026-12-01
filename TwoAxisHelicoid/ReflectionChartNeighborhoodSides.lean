import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! An actual reflection chart has two connected local sides exchanged by
the actual involution. This is a local statement, not a global separation
or an assumption about either component of the surface complement. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology Function
open scoped Topology ComplexConjugate

theorem reflection_chart_two_local_sides_in_neighborhood {M : Type*} [TopologicalSpace M]
    (f : M ≃ₜ M) (involutive : Involutive f) {p : M} (fixed : f p=p)
    (e : OpenPartialHomeomorph M ℂ) (source : p∈e.source) (center : e p=0)
    (reflection : ∀ q∈e.source, f q∈e.source → e (f q)=conj (e q))
    (V : Set M) (openV : IsOpen V) (pV : p∈V) :
    ∃ U A B : Set M, IsOpen U ∧ p∈U ∧ IsOpen A ∧ IsOpen B ∧
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      U\{q | f q=q}=A∪B ∧ f '' U=U ∧ f '' A=B ∧ f '' B=A ∧
      U⊆V ∧ U⊆closure (A∪B) := by
  have atZero : e.symm 0=p := by rw [← center,e.left_inv source]
  have target : (0 : ℂ)∈e.target := center ▸ e.map_source source
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), z∈e.target ∧ f (e.symm z)∈e.source ∧ e.symm z∈V := by
    have c := f.continuous.continuousAt.comp (e.symm.continuousAt target)
    have c' : Tendsto (f ∘ e.symm) (𝓝 (0 : ℂ)) (𝓝 p) := by
      simpa only [Function.comp_apply,atZero,fixed] using c.tendsto
    filter_upwards [e.open_target.mem_nhds target,
      c'.eventually (e.open_source.mem_nhds source),
      (e.symm.continuousAt target).eventually (by change V∈𝓝 (e.symm 0); rw [atZero]; exact openV.mem_nhds pV)] with z hz hf hv
    exact ⟨hz,hf,hv⟩
  obtain ⟨r,rp,ball⟩ := Metric.mem_nhds_iff.mp near
  let D := Metric.ball (0 : ℂ) r
  let H := D∩{z : ℂ | 0<z.im}
  let K := D∩{z : ℂ | z.im<0}
  let U := e.symm '' D
  let A := e.symm '' H
  let B := e.symm '' K
  have inside : D⊆e.target := fun z hz => (ball hz).1
  have inverse (z : ℂ) (hz : z∈D) :
      f (e.symm z)=e.symm (conj z) := by
    have conjugate : conj z∈D := by simpa only [D,mem_ball,dist_zero_right,norm_conj] using hz
    have eq := reflection (e.symm z) (e.map_target (inside hz)) (ball hz).2.1
    rw [e.right_inv (inside hz)] at eq
    apply e.injOn (ball hz).2.1 (e.map_target (inside conjugate))
    rw [eq,e.right_inv (inside conjugate)]
  have conjugateD {z : ℂ} (hz : z∈D) : conj z∈D := by
    simpa only [D,mem_ball,dist_zero_right,norm_conj] using hz
  have Hne : H.Nonempty := by
    refine ⟨(r/2 : ℝ)*I,?_,?_⟩
    · change dist ((r/2 : ℝ)*I) (0 : ℂ)<r
      rw [dist_zero_right,norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_pos (half_pos rp)]
      exact half_lt_self rp
    · change 0<((r/2 : ℝ)*I).im
      simpa using half_pos rp
  have Kne : K.Nonempty := by
    obtain ⟨z,hz,hp⟩ := Hne
    exact ⟨conj z,conjugateD hz,by simpa using neg_neg_of_pos (show 0<z.im from hp)⟩
  have openH : IsOpen H := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have openK : IsOpen K := isOpen_ball.inter (isOpen_lt continuous_im continuous_const)
  have connH : IsConnected H := ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isConnected Hne
  have connK : IsConnected K := ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_lt 0)).isConnected Kne
  have swapAB : f '' A=B := by
    ext q
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [inverse z hz.1]
      exact ⟨conj z,⟨conjugateD hz.1,by simpa using neg_neg_of_pos (show 0<z.im from hz.2)⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.symm (conj z),⟨conj z,⟨conjugateD hz.1,?_⟩,rfl⟩,?_⟩
      · simpa using neg_pos.mpr (show z.im<0 from hz.2)
      · rw [inverse _ (conjugateD hz.1),starRingEnd_self_apply]
  refine ⟨U,A,B,e.isOpen_image_symm_of_subset_target isOpen_ball inside,
    ⟨0,mem_ball_self rp,atZero⟩,
    e.isOpen_image_symm_of_subset_target openH (inter_subset_left.trans inside),
    e.isOpen_image_symm_of_subset_target openK (inter_subset_left.trans inside),
    connH.image _ (e.symm.continuousOn.mono (inter_subset_left.trans inside)),
    connK.image _ (e.symm.continuousOn.mono (inter_subset_left.trans inside)),?_,?_,?_,swapAB,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro q ⟨z,hz,eqz⟩ ⟨w,hw,eqw⟩
    have equal : z=w := e.symm.injOn (inside hz.1) (inside hw.1) (eqz.trans eqw.symm)
    rw [equal] at hz
    exact (lt_trans (show 0<w.im from hz.2) (show w.im<0 from hw.2)).false
  · ext q
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,notFixed⟩
      have nonzero : z.im≠0 := by
        intro zero
        apply notFixed
        change f (e.symm z)=e.symm z
        rw [inverse z hz]
        congr 1
        apply Complex.ext <;> simp [zero]
      rcases lt_or_gt_of_ne nonzero with negative|positive
      · exact Or.inr ⟨z,⟨hz,negative⟩,rfl⟩
      · exact Or.inl ⟨z,⟨hz,positive⟩,rfl⟩
    · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
      all_goals
        refine ⟨⟨z,hz.1,rfl⟩,?_⟩
        intro eq
        change f (e.symm z)=e.symm z at eq
        rw [inverse z hz.1] at eq
        have same := e.symm.injOn (inside (conjugateD hz.1)) (inside hz.1) eq
        have imaginary := congrArg Complex.im same
        simp only [conj_im] at imaginary
        have sign := hz.2
        simp only [mem_ofPred_eq] at sign
        linarith
  · ext q
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [inverse z hz]
      exact ⟨conj z,conjugateD hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨e.symm (conj z),⟨conj z,conjugateD hz,rfl⟩,by
        rw [inverse _ (conjugateD hz),starRingEnd_self_apply]⟩
  · rw [← swapAB,image_image]
    rw [show (fun x => f (f x))=id from funext involutive,image_id]

  · rintro q ⟨z,hz,rfl⟩
    exact (ball hz).2.2
  · rintro q ⟨z,hz,rfl⟩
    have nearSides : z∈closure (H∪K) := by
      rw [closure_union]
      rcases le_total 0 z.im with nonnegative|nonpositive
      · apply Or.inl
        apply (show IsOpen D from isOpen_ball).inter_closure
        exact ⟨hz,by rw [closure_setOfPred_lt_im]; exact nonnegative⟩
      · apply Or.inr
        apply (show IsOpen D from isOpen_ball).inter_closure
        exact ⟨hz,by rw [closure_setOfPred_im_lt]; exact nonpositive⟩
    have image := mem_closure_image (e.symm.continuousAt (inside hz)) nearSides
    simpa only [image_union] using image

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.reflection_chart_two_local_sides_in_neighborhood
