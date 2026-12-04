import TwoAxisHelicoid.FirstContactTangentPlanes
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
import Mathlib.Analysis.Normed.Module.HahnBanach
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Module
open scoped Topology ContDiff
/-- A transverse intersection of two surface charts in three-space cannot
consist of their centers alone. Both parameters can be chosen arbitrarily
close to the original pair on the same exact coincidence locus. -/
theorem transverse_surface_charts_meet_off_center_of_dim_three
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [FiniteDimensional ℝ W]
    (dimW : finrank ℝ W = 3)
    {F G : ℂ → W} {u v : ℂ} (eq : F u = G v)
    (smoothF : ContDiffAt ℝ 1 F u) (smoothG : ContDiffAt ℝ 1 G v)
    (iu : Injective (fderiv ℝ F u)) (iv : Injective (fderiv ℝ G v))
    (distinct : (fderiv ℝ F u).range ≠ (fderiv ℝ G v).range)
    {U V : Set ℂ} (un : U ∈ 𝓝 u) (vn : V ∈ 𝓝 v) :
    ∃ p ∈ U, ∃ q ∈ V, (p,q) ≠ (u,v) ∧ F p = G q := by
  let P := ContinuousLinearMap.fst ℝ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  let D := (fderiv ℝ F u).comp P - (fderiv ℝ G v).comp Q
  have surj : Surjective D := by
    intro y
    obtain ⟨a,b,ab⟩ := difference_surjective_of_distinct_tangent_planes _ _ iu iv
      (by rw [dimW]; norm_num) distinct y
    exact ⟨(a,b),ab⟩
  have ker : ∃ k : ℂ × ℂ, D k = 0 ∧ k ≠ 0 := by
    by_contra! empty
    have inj : Injective D := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (fun k hk => empty k hk))
    have dims := LinearMap.finrank_le_finrank_of_injective (f:=D.toLinearMap) inj
    rw [Module.finrank_prod,dimW] at dims
    norm_num at dims
  obtain ⟨k,kz,kn⟩ := ker
  obtain ⟨L,_,lk⟩ := exists_dual_vector ℝ k (norm_ne_zero_iff.mpr kn)
  have nonzero : L k ≠ 0 := by rw [lk]; exact norm_ne_zero_iff.mpr kn
  let H := fun z : ℂ × ℂ => (L z,F z.1-G z.2)
  have deriv : HasStrictFDerivAt H (L.prod D) (u,v) :=
    L.hasStrictFDerivAt.prodMk (((smoothF.hasStrictFDerivAt one_ne_zero).comp (u,v) P.hasStrictFDerivAt).sub
      ((smoothG.hasStrictFDerivAt one_ne_zero).comp (u,v) Q.hasStrictFDerivAt))
  have onto : Surjective (L.prod D) := by
    rintro ⟨t,y⟩
    obtain ⟨z,hz⟩ := surj y
    refine ⟨z+((t-L z)/(L k)) • k,Prod.ext ?_ ?_⟩
    · change L (z+_ • k)=t
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ nonzero];ring
    · change D (z+_ • k)=y
      rw [map_add,map_smul,kz,smul_zero,add_zero,hz]
  have im : H '' (U ×ˢ V) ∈ 𝓝 (L (u,v),(0:W)) := by
    have val : H (u,v) = (L (u,v),0) := Prod.ext rfl (sub_eq_zero.mpr eq)
    rw [←val,←deriv.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr onto)]
    exact Filter.image_mem_map (prod_mem_nhds un vn)
  have line : ContinuousAt (fun t:ℝ => (t,(0:W))) (L (u,v)) := continuousAt_id.prodMk continuousAt_const
  obtain ⟨t,nt,⟨⟨p,q⟩,hpq,hit⟩⟩ := ((show ∀ᶠ t : ℝ in 𝓝[≠] (L (u,v)), t ≠ L (u,v) from self_mem_nhdsWithin).and
    (show ∀ᶠ t : ℝ in 𝓝[≠] (L (u,v)), (t,(0:W)) ∈ H '' (U ×ˢ V) from nhdsWithin_le_nhds (line.preimage_mem_nhds im))).exists
  refine ⟨p,hpq.1,q,hpq.2,?_,sub_eq_zero.mp (congrArg Prod.snd hit)⟩
  intro same
  exact nt ((congrArg Prod.fst hit).symm.trans (congrArg L same))


theorem transverse_surface_charts_meet_off_center
    {F G : ℂ → E3} {u v : ℂ} (eq : F u = G v)
    (smoothF : ContDiffAt ℝ 1 F u) (smoothG : ContDiffAt ℝ 1 G v)
    (iu : Injective (fderiv ℝ F u)) (iv : Injective (fderiv ℝ G v))
    (distinct : (fderiv ℝ F u).range ≠ (fderiv ℝ G v).range)
    {U V : Set ℂ} (un : U ∈ 𝓝 u) (vn : V ∈ 𝓝 v) :
    ∃ p ∈ U, ∃ q ∈ V, (p,q) ≠ (u,v) ∧ F p = G q :=
  transverse_surface_charts_meet_off_center_of_dim_three (by rw [finrank_euclideanSpace_fin]) eq smoothF smoothG iu iv distinct un vn

/-- Distinct leaves that have smooth immersed punctured disks through the
same singular point must approach it with the same tangent plane. -/
theorem distinct_blowdown_leaf_disk_germs_have_common_tangent {s : PaperSurface} {a : ℕ → ℝ}
    {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x y o : E3} (singular : o ∈ S) (xr : x ∈ L \ S) (yr : y ∈ L \ S) (different : A.leaf x ≠ A.leaf y)
    (F G : ℂ → E3) (fx : F 0=o) (gy : G 0=o)
    (smoothF : ContDiffAt ℝ 1 F 0) (smoothG : ContDiffAt ℝ 1 G 0)
    (iu : Injective (fderiv ℝ F 0)) (iv : Injective (fderiv ℝ G 0))
    (punctF : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → F z ∈ A.leaf x)
    (punctG : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → G z ∈ A.leaf y) :
    (fderiv ℝ F 0).range = (fderiv ℝ G 0).range := by
  by_contra distinct
  obtain ⟨p,hp,q,hq,ne,eq⟩ := transverse_surface_charts_meet_off_center (fx.trans gy.symm)
    smoothF smoothG iu iv distinct punctF punctG
  have dis := (A.leaf_eq_or_disjoint x y).resolve_left different
  by_cases pz : p=0
  · subst p
    have qz : q ≠ 0 := fun h => ne (Prod.ext rfl h)
    have r := A.leaf_subset_regular yr (hq qz)
    exact r.2 ((eq.symm.trans fx).symm ▸ singular)
  by_cases qz : q=0
  · subst q
    have r := A.leaf_subset_regular xr (hp pz)
    exact r.2 ((eq.trans gy).symm ▸ singular)
  exact disjoint_left.mp dis (hp pz) (eq.symm ▸ hq qz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.transverse_surface_charts_meet_off_center
#print axioms TwoAxisHelicoid.Paper.distinct_blowdown_leaf_disk_germs_have_common_tangent
