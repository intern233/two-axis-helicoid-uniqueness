import TwoAxisHelicoid.PaperSpinRegularHeightTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Nonempty Y]

theorem spin_uniform_tube_of_weighted_motion {f b:Y→ℝ} (W:Y×ℝ→Y×ℝ)
    {Q:Set Y} (cq:IsCompact Q) (base:∀y,W (y,0)=(y,0)) (snd:∀p,(W p).2=p.2)
    (around:∀y∈Q,∀ᶠ p in 𝓝 (y,(0:ℝ)),ContMDiffAt PI PI ∞ W p ∧ f (W p).1=f p.1+b p.1*p.2) :
    ∃ (T:PartialDiffeomorph PI PI (Y×ℝ) (Y×ℝ) ∞) (δ:ℝ), 0<δ ∧
      Q ×ˢ Ioo (-δ) δ ⊆ T.source ∩ T.target ∧ (∀y,T (y,0)=(y,0)) ∧
      ∀p∈T.source,(T p).2=p.2 ∧ f (T p).1=f p.1+b p.1*p.2 := by
  let S:=Q ×ˢ ({0}:Set ℝ)
  obtain ⟨j,jS,jEq⟩:=spin_compact_local_diffeomorphism_extends (I:=PI) (J:=PI) W (cq.prod isCompact_singleton) (by
    rintro ⟨y,t⟩ ⟨_,rfl:t=0⟩ ⟨z,v⟩ ⟨_,rfl:v=0⟩ eq
    rwa [base,base] at eq) (by
    rintro ⟨⟨y,t⟩,yq,rfl:t=0⟩
    apply spin_height_transverse_slice_local base ((around y yq).mono (fun _ m=>m.1)) (d:=1) _ one_ne_zero
    simp only [snd]
    exact hasDerivAt_id' (0:ℝ))
  let G:=interior {p:Y×ℝ | f (W p).1=f p.1+b p.1*p.2}
  let e:=j.toOpenPartialHomeomorph.restr G
  have es:e.source=j.source ∩ G := j.toOpenPartialHomeomorph.restr_source' G isOpen_interior
  let T:PartialDiffeomorph PI PI (Y×ℝ) (Y×ℝ) ∞ :=
    { e with
      contMDiffOn_toFun := j.contMDiffOn_toFun.mono (es ▸ inter_subset_left)
      contMDiffOn_invFun := j.contMDiffOn_invFun.mono (fun z hz=>by
        have mz:=j.map_source (es ▸ e.map_target hz).1
        change e (e.symm z)∈j.target at mz
        rwa [e.right_inv hz] at mz) }
  have source:T.source=j.source ∩ G := es
  have equal (p:Y×ℝ) : W p=T p := congrFun jEq p
  have zero (y:Y):T (y,0)=(y,0) := (equal _).symm.trans (base y)
  have core:S⊆T.source ∩ T.target := by
    rintro ⟨y,t⟩ ⟨yq,rfl:t=0⟩
    have scr:(y,(0:ℝ))∈T.source := source ▸ ⟨jS ⟨yq,rfl⟩,mem_interior_iff_mem_nhds.mpr ((around y yq).mono (fun _ m=>m.2))⟩
    exact ⟨scr,zero y ▸ T.map_source scr⟩
  obtain ⟨_,V,_,vo,sub,inV,tube⟩:= generalized_tube_lemma cq isCompact_singleton (T.open_source.inter T.open_target) core
  obtain ⟨δ,dp,near⟩:= Metric.mem_nhds_iff.mp (vo.mem_nhds (inV (mem_singleton _)))
  refine ⟨T,δ,dp,?_,zero,?_⟩
  · rintro ⟨y,t⟩ ⟨yq,ht⟩
    exact tube ⟨sub yq,near (by rw [mem_ball,Real.dist_eq,sub_zero];exact abs_lt.mpr ht)⟩
  · intro p m
    rw [←equal]
    exact ⟨snd p,interior_subset (s:={q:Y×ℝ | f (W q).1=f q.1+b q.1*q.2}) (source ▸ m).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_uniform_tube_of_weighted_motion
