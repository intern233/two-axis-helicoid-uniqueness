import TwoAxisHelicoid.PaperPathTransportInTheExteriorOfEverySecondarySlabIsAnOrderPreservingBijectionOfTheActualStrictInteriorSpatialHeightFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Surjectivity makes an interior endpoint of an increasing orbit a
fixed point, even if the true height fiber has gaps. -/
theorem an_increasing_true_height_orbit_of_an_order_preserving_bijection_on_a_relatively_closed_slab_fiber_limits_to_its_upper_face_or_a_fixed_point
    {A:Type*}(H:A→ℝ)(inj:Injective H)(e:A ≃ A)(ord:∀x y,H x<H y ↔ H (e x)<H (e y))
    {lo hi:ℝ}(band:∀x,H x∈Ioo lo hi)
    (closed:∀f:ℕ→A,∀h∈Ioo lo hi,Tendsto (H ∘ f) atTop (𝓝 h) → ∃z,H z=h)
    (x:A)(up:H x<H (e x)):
    ∃f:ℕ→A,f 0=x ∧ (∀j,f (j+1)=e (f j)) ∧ StrictMono (H ∘ f) ∧
      ∃h,H x<h ∧ h≤hi ∧ Tendsto (H ∘ f) atTop (𝓝 h) ∧
        (h=hi ∨ ∃z,H z=h ∧ e z=z) := by
  let f:ℕ→A:=fun n=>Nat.rec x (fun _ y=>e y) n
  have step(n:ℕ):f (n+1)=e (f n):=rfl
  have run(n:ℕ):H (f n)<H (f (n+1)):=by
    induction n with
    | zero=>exact up
    | succ n ih=>exact (ord _ _).mp ih
  have mono:StrictMono (H ∘ f):=strictMono_nat_of_lt_succ run
  have bounded:BddAbove (range (H ∘ f)):=⟨hi,by rintro _ ⟨j,rfl⟩;exact (band _).2.le⟩
  let h:=⨆n,H (f n)
  have below(i:ℕ):H (f i)≤h:=le_ciSup bounded i
  have above:h≤hi:=ciSup_le fun i=>(band _).2.le
  have lim:Tendsto (H ∘ f) atTop (𝓝 h):=tendsto_atTop_ciSup mono.monotone bounded
  have xh:H x<h:=up.trans_le (below 1)
  refine ⟨f,rfl,step,mono,h,xh,above,lim,?_⟩
  by_cases eq:h=hi
  · exact Or.inl eq
  right
  obtain ⟨z,atH⟩:=closed f h ⟨(band x).1.trans xh,lt_of_le_of_ne above eq⟩ lim
  have forward(a b:A):H a≤H b ↔ H (e a)≤H (e b):=by rw [←not_lt,←not_lt,(ord b a)]
  have hz:H (e z)≤H z:=by
    have back(i:ℕ):H (f i)≤H (e.symm z):=by
      apply (forward _ _).mpr
      rw [e.apply_symm_apply,←step,atH]
      exact below (i+1)
    have hh:H z≤H (e.symm z):=atH ▸ ciSup_le back
    simpa only [e.apply_symm_apply] using (forward _ _).mp hh
  have rev:H z≤H (e z):=by
    rw [atH]
    apply ciSup_le
    intro i
    exact (run i).le.trans (by rw [step];exact (forward _ _).mp ((below i).trans_eq atH.symm))
  exact ⟨z,atH,inj (le_antisymm hz rev)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_increasing_true_height_orbit_of_an_order_preserving_bijection_on_a_relatively_closed_slab_fiber_limits_to_its_upper_face_or_a_fixed_point
