import TwoAxisHelicoid.PaperEveryIncreasingOrbitInARelativelyClosedStrictHeightFiberOfAnOrderPreservingBijectionConvergesEitherToItsUpperFaceOrToAnInteriorFixedPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem on_a_relatively_closed_nonfixed_strict_height_fiber_the_two_opposite_orbits_from_each_mark_tend_to_both_slab_faces
    {A:Type*}(H:A→ℝ)(inj:Injective H)(e:A ≃ A)(ord:∀x y,H x<H y ↔ H (e x)<H (e y))
    {lo hi:ℝ}(band:∀x,H x∈Ioo lo hi)
    (closed:∀f:ℕ→A,∀h∈Ioo lo hi,Tendsto (H ∘ f) atTop (𝓝 h) → ∃z,H z=h)
    (fixed:∀z,e z≠z)(x:A):
    ∃d:A ≃ A,(d=e ∨ d=e.symm) ∧ ∃f g:ℕ→A,
      f 0=x ∧ g 0=x ∧ (∀j,f (j+1)=d (f j)) ∧ (∀j,g (j+1)=d.symm (g j)) ∧
      StrictMono (H ∘ f) ∧ StrictAnti (H ∘ g) ∧
      Tendsto (H ∘ f) atTop (𝓝 hi) ∧ Tendsto (H ∘ g) atTop (𝓝 lo) := by
  have rev(T:A ≃ A)(ord:∀x y,H x<H y ↔ H (T x)<H (T y))(x y):
      H x<H y ↔ H (T.symm x)<H (T.symm y):=by simpa only [T.apply_symm_apply] using (ord (T.symm x) (T.symm y)).symm
  have fromEither(d:A ≃ A)(od:∀x y,H x<H y ↔ H (d x)<H (d y))(nf:∀z,d z≠z)(upper:H x<H (d x)):
      ∃f g:ℕ→A,f 0=x ∧ g 0=x ∧ (∀j,f (j+1)=d (f j)) ∧ (∀j,g (j+1)=d.symm (g j)) ∧
        StrictMono (H ∘ f) ∧ StrictAnti (H ∘ g) ∧ Tendsto (H ∘ f) atTop (𝓝 hi) ∧ Tendsto (H ∘ g) atTop (𝓝 lo):=by
    obtain ⟨f,f0,next,inc,t,_,_,cv,alt⟩:=an_increasing_true_height_orbit_of_an_order_preserving_bijection_on_a_relatively_closed_slab_fiber_limits_to_its_upper_face_or_a_fixed_point H inj d od band closed x upper
    have yep:t=hi:=alt.elim id (by rintro ⟨q,_,eq⟩;exact (nf q eq).elim)
    let G:=fun z:A=> -H z
    have ti:Injective G:=fun u v eq=>inj (neg_inj.mp eq)
    have gt:∀z,G z∈Ioo (-hi) (-lo):=fun z=>⟨neg_lt_neg (band z).2,neg_lt_neg (band z).1⟩
    have nd:∀z y,G z<G y ↔ G (d.symm z)<G (d.symm y):=fun z y=>by
      change -H z< -H y ↔ -H (d.symm z)< -H (d.symm y)
      simpa only [neg_lt_neg_iff] using rev d od y z
    have close(f:ℕ→A)(t:ℝ)(ht:t∈Ioo (-hi) (-lo))(c:Tendsto (G ∘ f) atTop (𝓝 t)):∃z,G z=t:=by
      have c':Tendsto (H ∘ f) atTop (𝓝 (-t)):=by simpa only [G,comp_def,neg_neg] using c.neg
      obtain ⟨z,hz⟩:=closed f (-t) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩ c'
      exact ⟨z,by change -H z=t;rw [hz,neg_neg]⟩
    have decrease:H (d.symm x)<H x:=by simpa only [d.apply_symm_apply] using (od (d.symm x) x).mpr (by simpa only [d.apply_symm_apply] using upper)
    obtain ⟨g,g0,back,down,b,_,_,cg,choice⟩:=an_increasing_true_height_orbit_of_an_order_preserving_bijection_on_a_relatively_closed_slab_fiber_limits_to_its_upper_face_or_a_fixed_point G ti d.symm nd gt close x (neg_lt_neg decrease)
    have low:b= -lo:=choice.elim id (by rintro ⟨z,_,h⟩;have eq:=congrArg d h;rw [d.apply_symm_apply] at eq;exact (nf z eq.symm).elim)
    refine ⟨f,g,f0,g0,next,back,inc,(fun _ _ h=>neg_lt_neg_iff.mp (down h)),yep ▸ cv,?_⟩
    have cg':Tendsto (H ∘ g) atTop (𝓝 (-b)):=by simpa only [G,comp_def,neg_neg] using cg.neg
    simpa only [low,neg_neg] using cg'
  have neq:H (e x)≠H x:=fun h=>fixed x (inj h)
  rcases lt_or_gt_of_ne neq with below|up
  · refine ⟨e.symm,Or.inr rfl,fromEither e.symm (rev e ord) ?_ ?_⟩
    · intro z hz
      have eq:=congrArg e hz
      rw [e.apply_symm_apply] at eq
      exact fixed z eq.symm
    · apply (ord x (e.symm x)).mpr
      simpa only [e.apply_symm_apply] using below
  · exact ⟨e,Or.inl rfl,fromEither e ord fixed up⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_relatively_closed_nonfixed_strict_height_fiber_the_two_opposite_orbits_from_each_mark_tend_to_both_slab_faces
